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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 70. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B69

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL287 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W159 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL473 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W181 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL336 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W70 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL348 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W80 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL546 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W44 m → W185 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL351 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W31 m → W42 m → False
  cL334 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W181 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  ct5540 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → W125 m → W139 m → False

theorem t5462 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch7 m
    (fun h42 => ctx.cL439 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h61) h35)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h46 => ctx.cL682 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h70) (Seeds.swap_first h46) (Seeds.swap_first h83) (Seeds.swap_last h15))
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t5463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch11 m
    (fun h66 => ctx.cL439 (r272 m) h61 h66 (Seeds.swap_last h0) h98 (Seeds.swap_last h26) h83)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => t5462 ctx m h7 h15 h26 h35 h61 h70 h83 h98)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t5464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h83 : W83 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t5463 ctx m h0 h7 h15 h26 h35 h61 h83 h98)
    (fun h99 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h83 : W83 m) : False :=
  branch20 m
    (fun h120 => t5464 ctx m h0 h7 h15 h26 h35 h61 h83 h120)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))

theorem t5466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h96 : W96 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => Seeds.six57 (r4128 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h83)) h0 (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h96))
    (fun h67 => ctx.cL247 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h67 h44 (Seeds.swap_first h35))
    (fun h68 => ctx.cL465 (r126 m) h7 h0 h68 h96 h142)
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t5467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => t5466 ctx m h0 h7 h15 h35 h44 h64 h83 h96 h142)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.six47 (r4128 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h142)) h0 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h35))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => t5467 ctx m h0 h7 h15 h26 h35 h44 h64 h83 h142)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t5469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h139 : W139 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL188 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h139 (Seeds.swap_last (Seeds.swap_first h66)) h46 (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h67 => ctx.cL190 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h83) h67 h46 (Seeds.swap_first h35))
    (fun h68 => Seeds.unit66 (r1237 m) (Seeds.swap_first h26) (Seeds.swap_first h68) (Seeds.swap_first h184) (Seeds.swap_first h159))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t5470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h180) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h26))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL448 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t5469 ctx m h0 h7 h15 h26 h35 h46 h64 h83 h139 h159 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t5471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL296 m h0 h7 h26 h46 h64 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t5470 ctx m h0 h7 h15 h26 h35 h46 h64 h83 h139 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem t5472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t5471 ctx m h0 h7 h15 h26 h35 h46 h64 h83 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t5473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h83 : W83 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t5468 ctx m h0 h7 h15 h26 h35 h44 h64 h83)
    (fun h45 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h46 => t5472 ctx m h0 h7 h15 h26 h35 h46 h64 h83)
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t5474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h83 : W83 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5465 ctx m h0 h7 h15 h26 h35 h61 h83)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL143 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)) h83 h35 h15)
    (fun h64 => t5473 ctx m h0 h7 h15 h26 h35 h64 h83)
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem L415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h83 : W83 m) : False :=
  t5474 ctx m h0 h7 h15 h26 h35 h83

theorem t5475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit100 (r3697 m) (Seeds.swap_last h15) h26 (Seeds.swap_first h142) (Seeds.swap_first h185) h0)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h185 : W185 m) : False :=
  t5475 ctx m h0 h7 h15 h26 h44 h185

theorem t5476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.five2 (r1704 m) (Seeds.swap_first h120) h63 h184 h140)
    (fun h121 => Seeds.six35 (r2654 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h83) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h0) (Seeds.swap_last h26))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL312 m h0 h7 h26 h83 h98 h125)

theorem t5477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six85 (r294 m) (Seeds.swap_first h15) h42 (Seeds.swap_last h26) h34 (Seeds.swap_first h181) h98 (Seeds.swap_last h0))
    (fun h182 => ctx.cL20 (r1730 m) (Seeds.swap_last h63) h182 h98)
    (fun h183 => ctx.cL20 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))
    (fun h184 => t5476 ctx m h0 h7 h26 h34 h42 h63 h67 h83 h98 h140 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t5478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL348 (r722 m) (Seeds.swap_first h0) h15 h7 h34 h26 h139)
    (fun h140 => t5477 ctx m h0 h7 h15 h26 h34 h42 h63 h67 h83 h98 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t5479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch7 m
    (fun h42 => t5478 ctx m h0 h7 h15 h26 h34 h42 h63 h67 h83 h98)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL247 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_last h67) (Seeds.swap_last h7) h63)
    (fun h45 => ctx.cL16 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h67))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL3 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_first h15))
    (fun h34 => t5479 ctx m h0 h7 h15 h26 h34 h63 h67 h83 h98)
    (fun h35 => L415 ctx m h0 h7 h15 h26 h35 h83)

theorem t5481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h67 : W67 m) (h83 : W83 m) (h99 : W99 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL319 m h0 h7 h15 h26 h32 h99)
    (fun h33 => ctx.cL3 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_first h15))
    (fun h34 => ctx.cL93 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h7 (Seeds.swap_first h99) (Seeds.swap_first h83) (Seeds.swap_last h67))
    (fun h35 => L415 ctx m h0 h7 h15 h26 h35 h83)

theorem t5482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h99 : W99 m) : False :=
  branch7 m
    (fun h42 => t5481 ctx m h0 h7 h15 h26 h42 h67 h83 h99)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL247 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_last h67) (Seeds.swap_last h7) h63)
    (fun h45 => ctx.cL16 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h67))
    (fun h46 => ctx.cL270 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 (Seeds.swap_last h83) h46 (Seeds.swap_first h99))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t5480 ctx m h0 h7 h15 h26 h63 h67 h83 h98)
    (fun h99 => t5482 ctx m h0 h7 h15 h26 h63 h67 h83 h99)
    (fun h100 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h64 : W64 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL24 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last h67))
    (fun h100 => ctx.cL499 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h100) (Seeds.swap_last h7) (Seeds.swap_first h64) h0)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h67 : W67 m) (h83 : W83 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL298 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_first h46) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h99 => ctx.cL270 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 (Seeds.swap_last h83) h46 (Seeds.swap_first h99))
    (fun h100 => L546 ctx (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h100 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h139))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h67 : W67 m) (h83 : W83 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t5485 ctx m h0 h7 h15 h26 h32 h46 h67 h83 h139)
    (fun h33 => ctx.cL3 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_first h15))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => L415 ctx m h0 h7 h15 h26 h35 h83)

theorem t5487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t5486 ctx m h0 h7 h15 h26 h46 h67 h83 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t5488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t5484 ctx m h0 h7 h26 h44 h64 h67 h83)
    (fun h45 => ctx.cL16 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h67))
    (fun h46 => t5487 ctx m h0 h7 h15 h26 h46 h67 h83)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t5483 ctx m h0 h7 h15 h26 h63 h67 h83)
    (fun h64 => t5488 ctx m h0 h7 h15 h26 h64 h67 h83)
    (fun h65 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem L414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h67 : W67 m) (h83 : W83 m) : False :=
  t5489 ctx m h0 h7 h15 h26 h67 h83

theorem L351 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h42 : W42 m) : False :=
  Seeds.six64 (r126 m) h0 (Seeds.swap_first h15) h31 h27 h42 h7

theorem t5490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h61 : W61 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r3207 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL473 m h0 h7 h27 h68 h181)
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL296 (r126 m) h7 h0 h61 h70 h27 h181)
    (fun h71 => Seeds.five21 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h15)) h47 (Seeds.swap_last (Seeds.swap_first h27)))

theorem t5491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL3 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127))
    (fun h128 => ctx.cL119 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 (Seeds.swap_last h128) h181)
    (fun h129 => Seeds.six11 (r3204 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h130 => ctx.cL143 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last h139) (Seeds.swap_first h80) (Seeds.swap_first h0) (Seeds.swap_last h65))
    (fun h131 => Seeds.six17 (r3756 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h27) (Seeds.swap_first h131) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h159)))

theorem t5492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r610 m) h15 h157 h181)
    (fun h158 => ctx.cL20 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => t5491 ctx m h0 h7 h15 h27 h47 h65 h80 h120 h139 h159 h181)
    (fun h160 => Seeds.five21 (r4046 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h82 : W82 m) (h120 : W120 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL3 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127))
    (fun h128 => ctx.cL119 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 (Seeds.swap_last h128) h181)
    (fun h129 => Seeds.six11 (r3204 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => L415 ctx (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h82 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t5494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h82 : W82 m) (h120 : W120 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL404 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h120 (Seeds.swap_first h181) (Seeds.swap_last h47))
    (fun h32 => t5493 ctx m h0 h7 h15 h27 h32 h65 h82 h120 h139 h181)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem t5495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t5492 ctx m h0 h7 h15 h27 h47 h65 h80 h120 h139 h181)
    (fun h81 => ctx.cL20 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => t5494 ctx m h0 h7 h15 h27 h47 h65 h82 h120 h139 h181)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h120 : W120 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5490 ctx m h0 h7 h15 h27 h47 h61 h181)
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit60 (r4242 m) (Seeds.swap_last h15) (Seeds.swap_last h27) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t5495 ctx m h0 h7 h15 h27 h47 h65 h120 h139 h181)

theorem t5497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t5496 ctx m h0 h7 h15 h27 h47 h120 h139 h181)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))

theorem t5498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h79 : W79 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => ctx.cL592 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h27) (Seeds.swap_last h120))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => L414 ctx (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h181) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))

theorem t5499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h140 : W140 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5498 ctx m h0 h7 h27 h47 h79 h159 h181)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => ctx.cL20 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => ctx.cL121 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h15) (Seeds.swap_last h27))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r610 m) h15 h157 h181)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t5499 ctx m h0 h7 h15 h27 h47 h140 h159 h181)
    (fun h160 => ctx.cL220 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h0))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t5497 ctx m h0 h7 h15 h27 h47 h139 h181)
    (fun h140 => t5500 ctx m h0 h7 h15 h27 h47 h140 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => ctx.cL16 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h27))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem L334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h47 : W47 m) (h181 : W181 m) : False :=
  t5501 ctx m h0 h7 h15 h27 h47 h181

theorem t5502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h96) h27)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL287 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h99 (Seeds.swap_first h181))
    (fun h100 => ctx.cL336 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h101 => Seeds.unit6 (r1874 m) (Seeds.swap_last h181) h70 h101)

theorem t5503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t5502 ctx m h0 h7 h27 h32 h46 h70 h79 h120 h143 h181)

theorem t5504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.six7 (r368 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h15 (Seeds.swap_last h7) (Seeds.swap_last h0) h42 h32)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h15))
    (fun h46 => t5503 ctx m h0 h7 h15 h27 h32 h46 h70 h79 h120 h181)
    (fun h47 => L334 ctx m h0 h7 h15 h27 h47 h181)

theorem t5505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL297 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) h79 (Seeds.swap_last h65) (Seeds.swap_first h35) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))
    (fun h45 => ctx.cL20 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h15))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => L334 ctx m h0 h7 h15 h27 h47 h181)

theorem t5506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five36 (r534 m) (Seeds.swap_last h31) (Seeds.swap_last h79) (Seeds.swap_first h27) (Seeds.swap_last h181) (Seeds.swap_first h120))
    (fun h32 => t5504 ctx m h0 h7 h15 h27 h32 h70 h79 h120 h181)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t5505 ctx m h0 h7 h15 h27 h35 h65 h70 h79 h181)

theorem t5507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL296 (r126 m) h7 h0 h61 h70 h27 h181)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit60 (r4242 m) (Seeds.swap_last h15) (Seeds.swap_last h27) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t5506 ctx m h0 h7 h15 h27 h65 h70 h79 h120 h181)

theorem t5508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r392 m) h79 h66 (Seeds.swap_first h181))
    (fun h67 => ctx.cL20 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h79) (Seeds.swap_first h67))
    (fun h68 => ctx.cL473 m h0 h7 h27 h68 h181)
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => t5507 ctx m h0 h7 h15 h27 h70 h79 h120 h181)
    (fun h71 => ctx.cL650 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h79) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t5509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t5508 ctx m h0 h7 h15 h27 h79 h120 h181)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))

theorem L396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h79 : W79 m) (h181 : W181 m) : False :=
  t5509 ctx m h0 h7 h15 h27 h79 h181

theorem t5510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h83 : W83 m) (h131 : W131 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.five35 (r246 m) (Seeds.swap_last h0) h97 h15 h83 h142)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL139 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h142)) h131)
    (fun h100 => Seeds.five35 (r4142 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t5511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h131 : W131 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL289 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h79 (Seeds.swap_last (Seeds.swap_first h131)) h31 h161)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t5510 ctx m h0 h15 h28 h31 h44 h83 h131 h142 h161)

theorem t5512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t5511 ctx m h0 h7 h15 h28 h31 h44 h131 h142 h161)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t5513 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h83 : W83 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit111 (r1431 m) (Seeds.swap_last h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h28) (Seeds.swap_first h131) (Seeds.swap_first h61))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.five21 (r4008 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h63) (Seeds.swap_last h28))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t5514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL289 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h79 (Seeds.swap_last (Seeds.swap_first h131)) h31 h161)
    (fun h80 => Seeds.unit83 (r1412 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h46) h28 h161 h31)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t5513 ctx m h0 h7 h15 h28 h83 h131)

theorem t5515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r625 m) h28 h31 (Seeds.swap_last h42) (Seeds.swap_first h161) (Seeds.swap_last h131))
    (fun h43 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h44 => t5512 ctx m h0 h7 h15 h28 h31 h44 h131 h161)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t5514 ctx m h0 h7 h15 h28 h31 h46 h131 h161)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.six14 (r2412 m) h139 (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h65) (Seeds.swap_last h28) (Seeds.swap_first h121) (Seeds.swap_last h131))
    (fun h140 => ctx.cL465 (r914 m) (Seeds.swap_last h15) h140 h121 h28 (Seeds.swap_last h69))
    (fun h141 => L415 ctx (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h141 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h142 => ctx.cL195 (r170 m) (Seeds.swap_last h7) h79 h69 (Seeds.swap_last h142) h161)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t5517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h69 : W69 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5516 ctx m h0 h7 h15 h28 h33 h65 h69 h79 h121 h131 h161)
    (fun h80 => ctx.cL659 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h161 h131 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => L415 ctx (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h82 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h83 => ctx.cL573 (r912 m) (Seeds.swap_last h15) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t5518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h69 : W69 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t5517 ctx m h0 h7 h15 h28 h33 h65 h69 h121 h131 h161)

theorem t5519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h69 : W69 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.six37 (r746 m) h131 h28 h120 h7 h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h161))
    (fun h121 => t5518 ctx m h0 h7 h15 h28 h33 h69 h121 h131 h161)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL20 (r3992 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit6 (r3446 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t5520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h67 => ctx.cL650 (r3992 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h15) (Seeds.swap_last h28))
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => t5519 ctx m h0 h7 h15 h28 h33 h69 h131 h161)
    (fun h70 => Seeds.five13 (r1500 m) (Seeds.swap_last (Seeds.swap_first h7)) h70 h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t5521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5515 ctx m h0 h7 h15 h28 h31 h131 h161)
    (fun h32 => ctx.cL20 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)
    (fun h33 => t5520 ctx m h0 h7 h15 h28 h33 h131 h161)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h131 : W131 m) (h161 : W161 m) : False :=
  t5521 ctx m h0 h7 h15 h28 h131 h161

theorem t5522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h70 : W70 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six64 (r126 m) h0 (Seeds.swap_first h15) h31 h27 h42 h7)
    (fun h32 => Seeds.six7 (r368 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h15 (Seeds.swap_last h7) (Seeds.swap_last h0) h42 h32)
    (fun h33 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL138 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h15 h139)

theorem t5523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => t5522 ctx m h0 h7 h15 h27 h42 h70 h120 h139)
    (fun h121 => ctx.cL659 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h42) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.five34 (r1742 m) (Seeds.swap_last h124) (Seeds.swap_last h70) (Seeds.swap_first h139) (Seeds.swap_first h80) (Seeds.swap_first h42))
    (fun h125 => ctx.cL408 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h97) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h120 : W120 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL6 (r86 m) (Seeds.swap_last h42) h31 (Seeds.swap_first h159) (Seeds.swap_last h120))
    (fun h32 => Seeds.six7 (r368 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h15 (Seeds.swap_last h7) (Seeds.swap_last h0) h42 h32)
    (fun h33 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL182 (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_first h159) (Seeds.swap_last h35) h15 (Seeds.swap_first h70))

theorem t5525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.six1 (r200 m) (Seeds.swap_first h158) (Seeds.swap_first h139) h80 h0 (Seeds.swap_last h97) (Seeds.swap_last h42))
    (fun h159 => t5524 ctx m h0 h7 h15 h28 h42 h70 h120 h159)
    (fun h160 => ctx.cL37 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 h70 (Seeds.swap_first h160))
    (fun h161 => Seeds.six63 (r896 m) (Seeds.swap_first h0) (Seeds.swap_first h97) (Seeds.swap_last h70) h139 (Seeds.swap_last h120) h161 (Seeds.swap_last h28))

theorem t5526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h63 : W63 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.five13 (r3264 m) (Seeds.swap_first h125) (Seeds.swap_first h97) (Seeds.swap_first h180) (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h181 => ctx.cL20 (r1970 m) (Seeds.swap_last h70) (Seeds.swap_last h181) (Seeds.swap_last h97))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cK55 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_first h184) (Seeds.swap_last h97) h63)
    (fun h185 => ctx.cL121 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h185) (Seeds.swap_last h97) h0)

theorem t5527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six52 (r272 m) (Seeds.swap_last h125) (Seeds.swap_first h28) h42 (Seeds.swap_first h139) h61 (Seeds.swap_last h0) h97)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t5526 ctx m h0 h15 h63 h70 h80 h97 h125)
    (fun h64 => ctx.cL20 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => t5525 ctx m h0 h7 h15 h28 h42 h70 h80 h97 h120 h139)
    (fun h121 => ctx.cL659 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h42) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five34 (r1742 m) (Seeds.swap_last h124) (Seeds.swap_last h70) (Seeds.swap_first h139) (Seeds.swap_first h80) (Seeds.swap_first h42))
    (fun h125 => t5527 ctx m h0 h7 h15 h28 h42 h70 h80 h97 h125 h139)

theorem t5529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL547 (r420 m) h97 (Seeds.swap_last h25) h42 (Seeds.swap_last h7) (Seeds.swap_first h70))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => t5523 ctx m h0 h7 h15 h27 h42 h70 h80 h97 h139)
    (fun h28 => t5528 ctx m h0 h7 h15 h28 h42 h70 h80 h97 h139)
    (fun h29 => ctx.cL87 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_last h42) (Seeds.swap_first h70) (Seeds.swap_last h7) (Seeds.swap_first h29))

theorem t5530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r1970 m) (Seeds.swap_last h70) (Seeds.swap_last h181) (Seeds.swap_last h97))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL99 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_last h42) (Seeds.swap_first h70) h63 (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h184 => Seeds.five2 (r1464 m) h63 (Seeds.swap_first h7) h80 h184)
    (fun h185 => ctx.cL121 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h185) (Seeds.swap_last h97) h0)

theorem t5531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL687 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h80) h42 (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t5530 ctx m h0 h7 h15 h42 h63 h70 h80 h97 h141)
    (fun h64 => ctx.cL20 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h65 => L414 ctx (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h141 h70 (Seeds.swap_last (Seeds.swap_first h65)))

theorem t5532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t5529 ctx m h0 h7 h15 h42 h70 h80 h97 h139)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => t5531 ctx m h0 h7 h15 h42 h70 h80 h97 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => ctx.cL70 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_last h7) (Seeds.swap_first h70) h143)

theorem t5533 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit107 (r608 m) h120 h131 (Seeds.swap_last h61) h42 h70)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit83 (r600 m) h70 h124 h7 h42 h15 h83)
    (fun h125 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t5534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL188 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h129 (Seeds.swap_last (Seeds.swap_first h42)) h70 (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t5533 ctx m h0 h7 h15 h42 h61 h70 h83 h97 h131)

theorem t5535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5534 ctx m h0 h7 h15 h42 h61 h70 h83 h97)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => ctx.cL126 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h70) (Seeds.swap_first h15) (Seeds.swap_last h0))
    (fun h64 => ctx.cL20 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h65 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t5536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h70 : W70 m) (h97 : W97 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => t5532 ctx m h0 h7 h15 h42 h70 h80 h97)
    (fun h81 => ctx.cL12 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last (Seeds.swap_first h42)) h81)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t5535 ctx m h0 h7 h15 h42 h70 h83 h97)

theorem L318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h70 : W70 m) (h97 : W97 m) : False :=
  t5536 ctx m h0 h7 h15 h42 h70 h97

theorem t5537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h125 : W125 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL408 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h43) (Seeds.swap_last h0))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL494 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h160) (Seeds.swap_first h130) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => ctx.cL16 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t5538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h125 : W125 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t5537 ctx m h0 h15 h34 h43 h71 h80 h125 h130 h139)
    (fun h81 => ctx.cL20 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h15)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t5539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h43 : W43 m) (h71 : W71 m) (h125 : W125 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2109 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => ctx.cL20 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h34 => t5538 ctx m h0 h7 h15 h34 h43 h71 h125 h130 h139)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t5540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h43 : W43 m) (h71 : W71 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => ctx.cL114 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h129 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h130 => t5539 ctx m h0 h7 h15 h43 h71 h125 h130 h139)
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L415 ctx, L546 ctx, L414 ctx, L351 ctx, L334 ctx, L396 ctx, L455 ctx, L318 ctx, t5540 ctx⟩

end SevenDirections.Checked.B69
