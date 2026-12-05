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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 42. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B41

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL102 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W83 m → W126 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL33 : ∀ m : Model G, W0 m → W7 m → W32 m → W125 m → W140 m → W180 m → False
  ct3258 : ∀ m : Model G, W0 m → W7 m → W28 m → W33 m → W43 m → W61 m → W125 m → W161 m → False
  ct3262 : ∀ m : Model G, W0 m → W7 m → W28 m → W33 m → W43 m → W63 m → W125 m → W126 m → W161 m → False
  ct3266 : ∀ m : Model G, W0 m → W7 m → W28 m → W33 m → W43 m → W63 m → W125 m → W129 m → W161 m → W181 m → False
  ct3268 : ∀ m : Model G, W7 m → W28 m → W33 m → W43 m → W63 m → W125 m → W129 m → W161 m → W182 m → False
  ct3269 : ∀ m : Model G, W0 m → W7 m → W28 m → W33 m → W43 m → W63 m → W125 m → W129 m → W138 m → W161 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  ct3347 : ∀ m : Model G, W0 m → W7 m → W15 m → W35 m → W44 m → W68 m → W129 m → W139 m → False

theorem t3270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.ct3269 m h0 h7 h28 h33 h43 h63 h125 h129 h138 h161 h184)
    (fun h139 => ctx.cL276 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h43) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h184)) h129)
    (fun h140 => ctx.cL16 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_last h184) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.ct3266 m h0 h7 h28 h33 h43 h63 h125 h129 h161 h181)
    (fun h182 => ctx.ct3268 m h7 h28 h33 h43 h63 h125 h129 h161 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t3270 ctx m h0 h7 h28 h33 h43 h63 h125 h129 h161 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.ct3262 m h0 h7 h28 h33 h43 h63 h125 h126 h161)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL22 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h128) h43 h7)
    (fun h129 => t3271 ctx m h0 h7 h28 h33 h43 h63 h125 h129 h161)
    (fun h130 => ctx.cL16 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h131 => Seeds.unit6 (r3446 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t3273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.ct3258 m h0 h7 h28 h33 h43 h61 h125 h161)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t3272 ctx m h0 h7 h28 h33 h43 h63 h125 h161)
    (fun h64 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h43 : W43 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => t3273 ctx m h0 h7 h28 h33 h43 h125 h161)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L73 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h43 : W43 m) (h125 : W125 m) (h161 : W161 m) : False :=
  t3274 ctx m h0 h7 h33 h43 h125 h161

theorem t3275 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.six14 (r2600 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h96) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit78 (r4688 m) h79 (Seeds.swap_last h0) h98 (Seeds.swap_last h7) (Seeds.swap_first h129) h140 h159)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit61 (r3540 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h159) (Seeds.swap_last h34) h0)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t3276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h140 : W140 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t3275 ctx m h0 h7 h26 h34 h47 h63 h66 h79 h121 h129 h140 h159)
    (fun h64 => Seeds.unit66 (r879 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h64) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h65 => ctx.cL236 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t3277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit6 (r1856 m) h181 h129 (Seeds.swap_first h159))
    (fun h182 => ctx.cL289 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_first h121) h182 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t3276 ctx m h0 h7 h14 h26 h34 h47 h66 h79 h121 h129 h140 h159 h184)
    (fun h185 => ctx.cL6 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h26)))

theorem t3278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => t3277 ctx m h0 h7 h14 h26 h34 h47 h66 h79 h121 h129 h140 h159)
    (fun h67 => Seeds.unit60 (r1379 m) h159 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit60 (r663 m) h71 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))

theorem t3279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL3 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h0) (Seeds.swap_first h159))
    (fun h139 => ctx.cL286 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h7)) h34 (Seeds.swap_first h0))
    (fun h140 => t3278 ctx m h0 h7 h14 h26 h34 h47 h79 h121 h129 h140 h159)
    (fun h141 => Seeds.six25 (r1806 m) (Seeds.swap_first h79) h47 h141 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t3280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t3279 ctx m h0 h7 h14 h26 h34 h47 h79 h121 h129 h159)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem t3281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h79 : W79 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.five37 (r2688 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h159) (Seeds.swap_last h0) (Seeds.swap_first h120) (Seeds.swap_last h79))
    (fun h121 => t3280 ctx m h0 h7 h14 h34 h47 h79 h121 h129 h159)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t3282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3281 ctx m h0 h7 h14 h34 h47 h79 h129 h159)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r629 m) h81 h129 (Seeds.swap_first h159))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL142 (r722 m) (Seeds.swap_first h0) h15 h34 h129 h159 (Seeds.swap_last h96))
    (fun h97 => ctx.cL190 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h7) (Seeds.swap_first h34) h15)
    (fun h98 => ctx.cL33 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h129 (Seeds.swap_last (Seeds.swap_first h47)) h27 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t3284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h47 : W47 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.five7 (r3060 m) (Seeds.swap_first h159) (Seeds.swap_first h26) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h15))
    (fun h27 => t3283 ctx m h0 h7 h15 h27 h34 h47 h129 h159)
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem t3285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3282 ctx m h0 h7 h14 h34 h47 h129 h159)
    (fun h15 => t3284 ctx m h0 h7 h15 h34 h47 h129 h159)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h129 : W129 m) (h159 : W159 m) : False :=
  t3285 ctx m h0 h7 h34 h47 h129 h159

theorem t3286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.six73 (r2552 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h156) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit80 (r1727 m) h139 (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t3287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h81 : W81 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL61 m h0 h7 h26 h61 h129 h139)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t3286 ctx m h0 h14 h26 h34 h63 h81 h125 h139)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h81 : W81 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t3287 ctx m h0 h7 h14 h26 h34 h81 h125 h129 h139)
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => ctx.cL231 m h0 h7 h14 h28 h34 h125)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h67 : W67 m) (h83 : W83 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit107 (r2835 m) h83 h42 (Seeds.swap_first h67) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => ctx.cL186 (r126 m) h7 h0 (Seeds.swap_last h14) h67 h43 h139)
    (fun h44 => ctx.cL160 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h139) h7 h125)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h83 : W83 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => ctx.cL243 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h66) (Seeds.swap_last h139) h125)
    (fun h67 => t3289 ctx m h0 h7 h14 h34 h67 h83 h125 h139)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t3291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3288 ctx m h0 h7 h14 h34 h81 h125 h129 h139)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3290 ctx m h0 h7 h14 h34 h83 h125 h129 h139)

theorem t3292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h80 : W80 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL47 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h15 (Seeds.swap_first h125) (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => ctx.cL47 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h15) h125 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit61 (r620 m) (Seeds.swap_first h101) (Seeds.swap_last h67) h80 (Seeds.swap_last h181) (Seeds.swap_first h129))

theorem t3293 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h80 : W80 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => t3292 ctx m h0 h7 h15 h34 h42 h67 h80 h125 h129 h139 h181)
    (fun h182 => ctx.cL218 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h80) (Seeds.swap_first h7))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r326 m) (Seeds.swap_last h67) (Seeds.swap_last h80) (Seeds.swap_last h184))
    (fun h185 => Seeds.unit61 (r659 m) (Seeds.swap_first h15) h80 (Seeds.swap_last h7) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t3294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h42 : W42 m) (h80 : W80 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r1192 m) h66 (Seeds.swap_last h139) (Seeds.swap_first h129) (Seeds.swap_first h42) (Seeds.swap_first h125))
    (fun h67 => t3293 ctx m h0 h7 h15 h34 h42 h67 h80 h125 h129 h139)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL114 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h129 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t3295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h80 : W80 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => t3294 ctx m h0 h7 h15 h34 h42 h80 h125 h129 h139)
    (fun h43 => ctx.cL265 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) h15 (Seeds.swap_first h125) (Seeds.swap_last h129))
    (fun h44 => ctx.cL160 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h139) h7 h125)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL225 (r722 m) (Seeds.swap_first h0) h15 h34 (Seeds.swap_last (Seeds.swap_first h47)) h129 h139)

theorem t3296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL29 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h34) (Seeds.swap_first h139) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL160 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h139) h7 h125)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL225 (r722 m) (Seeds.swap_first h0) h15 h34 (Seeds.swap_last (Seeds.swap_first h47)) h129 h139)

theorem t3297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t3296 ctx m h0 h7 h15 h26 h34 h125 h129 h139 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL240 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 (Seeds.swap_last (Seeds.swap_first h125)) h26 (Seeds.swap_first h160))
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t3298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h64 : W64 m) (h83 : W83 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => ctx.cL278 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h42) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h64)) h129)
    (fun h43 => ctx.cL312 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h44 => ctx.cL160 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h139) h7 h125)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL225 (r722 m) (Seeds.swap_first h0) h15 h34 (Seeds.swap_last (Seeds.swap_first h47)) h129 h139)

theorem t3299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h64 : W64 m) (h83 : W83 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL70 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h139))
    (fun h161 => t3298 ctx m h0 h7 h15 h27 h34 h64 h83 h125 h129 h139 h161)

theorem t3300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h83 : W83 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL266 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => t3299 ctx m h0 h7 h15 h27 h34 h64 h83 h125 h129 h139)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h83 : W83 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t3297 ctx m h0 h7 h15 h26 h34 h125 h129 h139)
    (fun h27 => t3300 ctx m h0 h7 h15 h27 h34 h83 h125 h129 h139)
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t3295 ctx m h0 h7 h15 h34 h80 h125 h129 h139)
    (fun h81 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3301 ctx m h0 h7 h15 h34 h83 h125 h129 h139)

theorem t3303 (_ctx : Inputs G) (m : Model G) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r2057 m) h67 h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t3304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.six17 (r3410 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h17) h42)
    (fun h98 => ctx.cL107 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) h81 (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t3303 ctx m h34 h42 h67 h81 h101 h125 h129 h139)

theorem t3305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t3304 ctx m h0 h7 h17 h34 h42 h63 h67 h81 h125 h129 h139)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit92 (r3544 m) (Seeds.swap_first h139) h17 (Seeds.swap_last h129) h42 (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h81 => t3305 ctx m h0 h7 h17 h34 h42 h67 h81 h125 h129 h139)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit107 (r2835 m) h83 h42 (Seeds.swap_first h67) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t3307 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h71 : W71 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit92 (r3544 m) (Seeds.swap_first h139) h17 (Seeds.swap_last h129) h42 (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h81 => Seeds.six19 (r1130 m) h71 (Seeds.swap_first h81) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t3308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r1192 m) h66 (Seeds.swap_last h139) (Seeds.swap_first h129) (Seeds.swap_first h42) (Seeds.swap_first h125))
    (fun h67 => t3306 ctx m h0 h7 h17 h34 h42 h67 h125 h129 h139)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t3307 ctx m h0 h7 h17 h34 h42 h71 h125 h129 h139)

theorem t3309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h64 : W64 m) (h96 : W96 m) (h125 : W125 m) (h129 : W129 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six74 (r14 m) (Seeds.swap_first h161) (Seeds.swap_last h182) (Seeds.swap_last h66) h7 h43 h129 (Seeds.swap_last h96))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL37 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h71) (Seeds.swap_last h125) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h43)))

theorem t3310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t3309 ctx m h0 h7 h34 h43 h64 h96 h125 h129 h161 h182)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL139 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h34))
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t3311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => t3310 ctx m h0 h7 h27 h34 h43 h64 h125 h129 h139 h161 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL276 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h43) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h184)) h129)
    (fun h185 => Seeds.unit66 (r387 m) h34 h185 (Seeds.swap_last (Seeds.swap_first h125)) h27)

theorem t3312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h64 : W64 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL70 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h139))
    (fun h161 => t3311 ctx m h0 h7 h27 h34 h43 h64 h125 h129 h139 h161)

theorem t3313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL266 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => t3312 ctx m h0 h7 h27 h34 h43 h64 h125 h129 h139)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3314 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL296 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h156) (Seeds.swap_last h17))
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit100 (r2273 m) (Seeds.swap_last h101) (Seeds.swap_last h7) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h43))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t3315 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t3314 ctx m h7 h17 h28 h34 h43 h101 h125 h129 h139 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.five40 (r3390 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h160)) h101 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h129))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t3316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => ctx.cL191 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) h96 h34 (Seeds.swap_first h129))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL243 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h28) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t3315 ctx m h7 h17 h28 h34 h43 h101 h125 h129 h139)

theorem t3317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t3313 ctx m h0 h7 h27 h34 h43 h125 h129 h139)
    (fun h28 => t3316 ctx m h0 h7 h17 h28 h34 h43 h125 h129 h139)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => t3308 ctx m h0 h7 h17 h34 h42 h125 h129 h139)
    (fun h43 => t3317 ctx m h0 h7 h17 h34 h43 h125 h129 h139)
    (fun h44 => ctx.cL160 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h139) h7 h125)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t3319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3291 ctx m h0 h7 h14 h34 h125 h129 h139)
    (fun h15 => t3302 ctx m h0 h7 h15 h34 h125 h129 h139)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t3318 ctx m h0 h7 h17 h34 h125 h129 h139)

theorem L93 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  t3319 ctx m h0 h7 h34 h125 h129 h139

theorem t3320 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h127 : W127 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL103 (r126 m) h7 h0 h17 h63 (Seeds.swap_first h138) h185)
    (fun h64 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))
    (fun h65 => ctx.cL302 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) h127 (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h43))

theorem t3322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t3321 ctx m h0 h7 h17 h34 h43 h80 h127 h138 h157 h185)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cL276 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) h129 (Seeds.swap_first h7) (Seeds.swap_first h80) (Seeds.swap_first h43))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL282 (r126 m) h7 h0 h80 h34 (Seeds.swap_first h138) (Seeds.swap_last h131))

theorem t3323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit72 (r3511 m) (Seeds.swap_last (Seeds.swap_first h7)) h34 (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h79))
    (fun h80 => t3322 ctx m h0 h7 h17 h34 h43 h80 h138 h157 h185)
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t3323 ctx m h0 h7 h17 h34 h43 h138 h157 h185)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t3325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3320 ctx m h0 h7 h14 h34 h157 h185)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t3324 ctx m h0 h7 h17 h34 h138 h157 h185)

theorem L60 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  t3325 ctx m h0 h7 h34 h138 h157 h185

theorem t3326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r368 m) h26 h42 h100 (Seeds.swap_last (Seeds.swap_first h139)) h126)
    (fun h127 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => ctx.cL61 m h0 h7 h26 h61 h129 h139)
    (fun h130 => ctx.cL70 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) (Seeds.swap_last h130) (Seeds.swap_first h81))
    (fun h131 => ctx.cL20 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t3327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t3326 ctx m h0 h7 h26 h42 h61 h81 h100 h125 h139 h158)
    (fun h82 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)

theorem t3328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3327 ctx m h0 h7 h26 h42 h61 h100 h125 h139 h158)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL246 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h26)) h158 (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h64 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3329 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.six74 (r540 m) (Seeds.swap_last (Seeds.swap_first h139)) h125 (Seeds.swap_last h61) (Seeds.swap_last h31) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h7))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL145 (r1160 m) (Seeds.swap_last h139) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL87 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL312 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last h126) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h127 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL70 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) (Seeds.swap_last h130) (Seeds.swap_first h81))
    (fun h131 => ctx.cL20 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t3331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => t3330 ctx m h0 h7 h61 h81 h100 h125 h139 h158 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL102 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h158) (Seeds.swap_first h42) (Seeds.swap_last h182) h33)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL87 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3329 ctx m h7 h31 h42 h61 h81 h100 h125 h139 h158)
    (fun h32 => Seeds.five13 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h42))
    (fun h33 => t3331 ctx m h0 h7 h28 h33 h42 h61 h81 h100 h125 h139 h158)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t3333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t3332 ctx m h0 h7 h28 h42 h61 h81 h100 h125 h139 h158)
    (fun h82 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)

theorem t3334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3333 ctx m h0 h7 h28 h42 h61 h100 h125 h139 h158)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL34 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_first h125) (Seeds.swap_first h100) (Seeds.swap_first h63))
    (fun h64 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t3328 ctx m h0 h7 h26 h42 h100 h125 h139 h158)
    (fun h27 => ctx.cL8 (r60 m) h42 h7 h27 (Seeds.swap_first h100))
    (fun h28 => t3334 ctx m h0 h7 h28 h42 h100 h125 h139 h158)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h70 : W70 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL61 m h0 h7 h26 h61 h129 h139)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => ctx.cL278 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h42) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h64)) h129)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r1192 m) h66 (Seeds.swap_last h139) (Seeds.swap_first h129) (Seeds.swap_first h42) (Seeds.swap_first h125))
    (fun h67 => Seeds.unit100 (r2992 m) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t3336 ctx m h0 h7 h26 h42 h70 h100 h125 h129 h139 h161)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t3338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r368 m) h26 h42 h100 (Seeds.swap_last (Seeds.swap_first h139)) h126)
    (fun h127 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.five0 (r504 m) h0 h26 (Seeds.swap_first h128) (Seeds.swap_first h161))
    (fun h129 => t3337 ctx m h0 h7 h26 h42 h100 h125 h129 h139 h161)
    (fun h130 => ctx.cL16 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h131 => ctx.cL20 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t3339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL242 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h42 h100)
    (fun h15 => ctx.cL6 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_first h81) (Seeds.swap_last h61))
    (fun h16 => ctx.cL165 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h17 => Seeds.unit59 (r1543 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h7) (Seeds.swap_last h125) h17 h61)

theorem t3340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t3339 ctx m h0 h7 h42 h61 h81 h100 h125 h139 h161 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit59 (r104 m) h182 h42 h100 h7 h33)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t3340 ctx m h0 h7 h33 h42 h61 h81 h100 h125 h139 h161)
    (fun h82 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)

theorem t3342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3341 ctx m h0 h7 h33 h42 h61 h100 h125 h139 h161)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL34 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_first h125) (Seeds.swap_first h100) (Seeds.swap_first h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five35 (r846 m) (Seeds.swap_first h0) h139 h31 h161 h100)
    (fun h32 => ctx.cL20 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)
    (fun h33 => t3342 ctx m h0 h7 h28 h33 h42 h100 h125 h139 h161)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t3344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t3338 ctx m h0 h7 h26 h42 h100 h125 h139 h161)
    (fun h27 => ctx.cL8 (r60 m) h42 h7 h27 (Seeds.swap_first h100))
    (fun h28 => t3343 ctx m h0 h7 h28 h42 h100 h125 h139 h161)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t3335 ctx m h0 h7 h42 h100 h125 h139 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => t3344 ctx m h0 h7 h42 h100 h125 h139 h161)

theorem L62 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h100 : W100 m) (h125 : W125 m) (h139 : W139 m) : False :=
  t3345 ctx m h0 h7 h42 h100 h125 h139

theorem t3346 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h68 : W68 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.six86 (r3008 m) (Seeds.swap_last h7) (Seeds.swap_last h35) h96 (Seeds.swap_last h68) (Seeds.swap_last (Seeds.swap_first h0)) h15)
    (fun h97 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t3346 ctx m h0 h7 h15 h35 h44 h68 h83 h129 h139)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L73 ctx, L238 ctx, L93 ctx, L60 ctx, L62 ctx, t3347 ctx⟩

end SevenDirections.Checked.B41
