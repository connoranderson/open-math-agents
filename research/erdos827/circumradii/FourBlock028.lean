import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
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

/-! Conditional deductions for the seven-point chord proof, block 29. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B28

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL304 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W43 m → W83 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL262 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W100 m → False
  cL193 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W157 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  ct2242 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W44 m → W81 m → W120 m → W142 m → False
  ct2246 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W35 m → W44 m → W81 m → W120 m → W127 m → W142 m → False
  ct2247 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W44 m → W66 m → W81 m → W127 m → W142 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL19 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W121 m → W138 m → False
  cL208 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W138 m → W157 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL27 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W161 m → False
  ct2324 : ∀ m : Model G, W7 m → W17 m → W25 m → W32 m → W46 m → W80 m → W123 m → W127 m → W138 m → W159 m → False

theorem t2248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => ctx.ct2247 m h0 h7 h16 h28 h35 h44 h66 h81 h127 h142)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL24 (r872 m) h120 h127 h142 (Seeds.swap_first h7) (Seeds.swap_last h69))
    (fun h70 => ctx.cL186 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL3 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h26 => ctx.cL117 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_last h81))
    (fun h27 => ctx.ct2246 m h0 h7 h16 h27 h35 h44 h81 h120 h127 h142)
    (fun h28 => t2248 ctx m h0 h7 h16 h28 h35 h44 h81 h120 h127 h142)
    (fun h29 => ctx.cL15 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29) h7)

theorem t2250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL152 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h157) (Seeds.swap_first h61) (Seeds.swap_last h81))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL278 (r1478 m) (Seeds.swap_first h66) h63 h0 h81 (Seeds.swap_last h142) (Seeds.swap_first h101))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.six31 (r912 m) (Seeds.swap_last (Seeds.swap_first h66)) h142 h120 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h81) (Seeds.swap_last h65) (Seeds.swap_first h0))

theorem t2251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL203 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h35))
    (fun h184 => t2250 ctx m h0 h7 h35 h66 h81 h101 h120 h129 h142 h157 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => ctx.cL143 (r1224 m) (Seeds.swap_last h16) h129 (Seeds.swap_last h157) (Seeds.swap_last h81) (Seeds.swap_last h96))
    (fun h97 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit60 (r1348 m) h129 h81 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t2251 ctx m h0 h7 h35 h44 h66 h81 h101 h120 h129 h142 h157)

theorem t2253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => ctx.cL214 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h156) (Seeds.swap_last h120))
    (fun h157 => t2252 ctx m h0 h7 h16 h35 h44 h66 h81 h120 h129 h142 h157)
    (fun h158 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL15 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h44))
    (fun h160 => ctx.cL20 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 h160)
    (fun h161 => ctx.cL278 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h142 (Seeds.swap_last h81) h161)

theorem t2254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => t2253 ctx m h0 h7 h16 h35 h44 h66 h81 h120 h129 h142)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL138 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h142 (Seeds.swap_last h70) (Seeds.swap_last h81))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t2249 ctx m h0 h7 h16 h35 h44 h81 h120 h127 h142)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t2254 ctx m h0 h7 h16 h35 h44 h81 h120 h129 h142)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct2242 m h0 h7 h16 h31 h44 h81 h120 h142)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => ctx.cL140 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h44) h33)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t2255 ctx m h0 h7 h16 h35 h44 h81 h120 h142)

theorem t2257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t2256 ctx m h0 h7 h16 h44 h81 h120 h142)
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L29 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) : False :=
  t2257 ctx m h0 h7 h16 h81 h120 h142

theorem t2258 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL22 (r2672 m) h131 (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28))
    (fun h32 => Seeds.six79 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last h180) h61 h7 (Seeds.swap_first h32) (Seeds.swap_last h66) (Seeds.swap_last h81) h28)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t2259 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => t2258 ctx m h0 h7 h16 h28 h61 h66 h81 h125 h131 h143 h156 h180)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => ctx.cL49 (r158 m) h66 h61 h0 h81 (Seeds.swap_last h26) (Seeds.swap_last h180))
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => t2259 ctx m h0 h7 h16 h28 h61 h66 h81 h125 h131 h143 h180)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => ctx.cL219 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h70) (Seeds.swap_last h143))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL66 (r3414 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h70))
    (fun h43 => t2261 ctx m h0 h7 h43 h61 h70 h81 h125 h143 h180)
    (fun h44 => Seeds.unit52 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h143) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => t2260 ctx m h0 h7 h16 h61 h66 h81 h125 h131 h143 h180)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t2262 ctx m h0 h7 h16 h61 h70 h81 h125 h131 h143 h180)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL90 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h61) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h143))
    (fun h127 => ctx.cL20 (r2318 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL16 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125) (Seeds.swap_first h0))
    (fun h131 => t2263 ctx m h0 h7 h16 h61 h81 h125 h131 h143 h180)

theorem t2265 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r1639 m) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h157) (Seeds.swap_last h125))
    (fun h158 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2266 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t2265 ctx m h0 h7 h42 h61 h81 h125 h143)
    (fun h43 => Seeds.unit66 (r871 m) (Seeds.swap_first h43) (Seeds.swap_first h66) h182 h143)
    (fun h44 => Seeds.unit52 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h143) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h69 : W69 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => ctx.cL74 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h143 (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => ctx.cL20 (r2318 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL16 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125) (Seeds.swap_first h0))
    (fun h131 => ctx.cL210 (r2694 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h81))

theorem t2268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.five35 (r3014 m) (Seeds.swap_first h26) h143 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h69))
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => t2267 ctx m h0 h16 h28 h69 h81 h125 h143)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t2266 ctx m h0 h7 h16 h61 h66 h81 h125 h143 h182)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2268 ctx m h0 h7 h16 h61 h69 h81 h125 h143 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t2264 ctx m h0 h7 h16 h61 h81 h125 h143 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t2269 ctx m h0 h7 h16 h61 h81 h125 h143 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r2720 m) (Seeds.swap_last h184) h125 (Seeds.swap_first h143))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => Seeds.five35 (r2880 m) (Seeds.swap_first h28) (Seeds.swap_first h81) h156 (Seeds.swap_last h182) h131)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h32 => t2271 ctx m h0 h7 h32 h81 h125 h131 h143 h156 h182)
    (fun h33 => ctx.cL231 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h33) (Seeds.swap_first h143) (Seeds.swap_first h131) (Seeds.swap_last h81))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t2273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t2272 ctx m h0 h7 h16 h42 h81 h125 h131 h143 h156 h182)
    (fun h157 => ctx.cL165 (r4016 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h182) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h7))
    (fun h158 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL145 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h127 => ctx.cL20 (r2318 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL16 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125) (Seeds.swap_first h0))
    (fun h131 => t2273 ctx m h0 h7 h16 h42 h63 h81 h125 h131 h143 h182)

theorem t2275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.six42 (r1980 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h156)) h182 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h125))
    (fun h157 => ctx.cL277 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h16))
    (fun h158 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => t2275 ctx m h0 h7 h16 h28 h43 h63 h81 h125 h143 h182)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t2274 ctx m h0 h7 h16 h42 h63 h81 h125 h143 h182)
    (fun h43 => t2276 ctx m h0 h7 h16 h43 h63 h81 h125 h143 h182)
    (fun h44 => Seeds.unit52 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h143) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t2277 ctx m h0 h7 h16 h63 h81 h125 h143 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r2720 m) (Seeds.swap_last h184) h125 (Seeds.swap_first h143))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2270 ctx m h0 h7 h16 h61 h81 h125 h143)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => t2278 ctx m h0 h7 h16 h63 h81 h125 h143)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L34 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h81 : W81 m) (h125 : W125 m) (h143 : W143 m) : False :=
  t2279 ctx m h0 h7 h16 h81 h125 h143

theorem t2280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h125 : W125 m) (h143 : W143 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.unit80 (r1029 m) h143 (Seeds.swap_first h7) (Seeds.swap_first h180) (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last h33))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL165 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h0))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL165 (r2696 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h180)) h157 (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h7))
    (fun h158 => t2280 ctx m h0 h7 h16 h33 h125 h143 h158 h180)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit72 (r2815 m) (Seeds.swap_last (Seeds.swap_first h0)) h82 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h31))
    (fun h32 => Seeds.six39 (r3240 m) h131 (Seeds.swap_last h82) (Seeds.swap_last h32) h16 (Seeds.swap_last h0) (Seeds.swap_first h180))
    (fun h33 => t2281 ctx m h0 h7 h16 h33 h82 h125 h131 h143 h180)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t2283 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL195 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_first h97) h143 (Seeds.swap_last h16))
    (fun h98 => Seeds.five13 (r4008 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h43) (Seeds.swap_last h28))
    (fun h99 => Seeds.five24 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h99) (Seeds.swap_last h82) (Seeds.swap_last h16) (Seeds.swap_first h69))
    (fun h100 => Seeds.five2 (r144 m) h61 h7 h82 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1331 m) h43 h66 (Seeds.swap_first h181))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2283 ctx m h7 h16 h28 h43 h61 h69 h82 h125 h131 h143 h156)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => t2284 ctx m h0 h7 h16 h28 h43 h61 h82 h125 h131 h143 h156 h181)
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL119 (r4134 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2286 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h97 : W97 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six20 (r1884 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h158)) h42 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) h0)
    (fun h32 => Seeds.six72 (r3606 m) h61 (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h131) (Seeds.swap_last h0) (Seeds.swap_last h42) (Seeds.swap_first h158))
    (fun h33 => Seeds.unit82 (r4608 m) (Seeds.swap_last h28) h158 (Seeds.swap_first h33) h97 h42 (Seeds.swap_last h131))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t2287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t2286 ctx m h0 h7 h16 h28 h42 h61 h82 h97 h125 h131 h143 h158)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.five13 (r3398 m) h143 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h100 => Seeds.five2 (r144 m) h61 h7 h82 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => t2287 ctx m h0 h7 h16 h28 h42 h61 h66 h82 h125 h131 h143 h158)
    (fun h43 => Seeds.unit60 (r1331 m) h43 h66 (Seeds.swap_first h181))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL119 (r4134 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL4 (r1994 m) (Seeds.swap_last h82) (Seeds.swap_last h181) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h28))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.five24 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h99) (Seeds.swap_last h82) (Seeds.swap_last h16) (Seeds.swap_first h69))
    (fun h100 => Seeds.five2 (r144 m) h61 h7 h82 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => t2288 ctx m h0 h7 h16 h28 h61 h66 h82 h125 h131 h143 h158 h181)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2289 ctx m h0 h7 h16 h28 h61 h69 h82 h158 h181)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => t2285 ctx m h0 h7 h16 h28 h61 h82 h125 h131 h143 h156 h181)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t2290 ctx m h0 h7 h16 h28 h61 h82 h125 h131 h143 h158 h181)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => Seeds.five36 (r3296 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h16))
    (fun h27 => Seeds.unit100 (r2753 m) h181 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h28 => t2291 ctx m h0 h7 h16 h28 h61 h82 h125 h131 h143 h181)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2293 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2292 ctx m h0 h7 h16 h61 h82 h125 h131 h143 h181)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL210 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last h143))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h125 : W125 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t2282 ctx m h0 h7 h16 h82 h125 h131 h143 h180)
    (fun h181 => t2293 ctx m h0 h7 h16 h82 h125 h131 h143 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r2720 m) (Seeds.swap_last h184) h125 (Seeds.swap_first h143))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h125 : W125 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => ctx.cL160 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h125)) h0)
    (fun h127 => ctx.cL20 (r2318 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL12 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h131 => t2294 ctx m h0 h7 h16 h82 h125 h131 h143)

theorem L213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h125 : W125 m) (h143 : W143 m) : False :=
  t2295 ctx m h0 h7 h16 h82 h125 h143

theorem t2296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL140 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six86 (r2354 m) (Seeds.swap_last (Seeds.swap_first h130)) h43 (Seeds.swap_first h98) (Seeds.swap_first h83) h16 (Seeds.swap_last h138))
    (fun h99 => ctx.cL260 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_first h16) h0)
    (fun h100 => ctx.cL262 m h0 h7 h16 h43 h83 h100)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h83 : W83 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL42 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h129 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h130 => t2296 ctx m h0 h7 h16 h43 h83 h130 h138)
    (fun h131 => ctx.cL43 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_first h131) (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h83 : W83 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t2297 ctx m h0 h7 h16 h43 h83 h121 h138)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L19 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h83 : W83 m) (h121 : W121 m) (h138 : W138 m) : False :=
  t2298 ctx m h0 h7 h16 h83 h121 h138

theorem t2299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h83 : W83 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL193 m h0 h7 h16 h43 h83 h157)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h83 : W83 m) (h138 : W138 m) (h157 : W157 m) : False :=
  t2299 ctx m h0 h7 h16 h83 h138 h157

theorem t2300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h101 : W101 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => L29 ctx (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h64) (Seeds.swap_last h138) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))
    (fun h131 => Seeds.six13 (r390 m) h101 (Seeds.swap_last h80) h43 (Seeds.swap_last h7) h16 (Seeds.swap_first h138) (Seeds.swap_last h131) (Seeds.swap_last h25))

theorem t2301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => L29 ctx (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t2300 ctx m h0 h7 h16 h25 h43 h64 h80 h101 h123 h138)

theorem t2302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t2301 ctx m h0 h7 h16 h25 h43 h64 h80 h123 h138)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL70 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_first h138) h0 (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h83 => ctx.cL304 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last h123) (Seeds.swap_first h138) (Seeds.swap_last h16))

theorem t2303 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h157 => Seeds.unit107 (r1394 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17))
    (fun h158 => Seeds.six33 (r3992 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h123) (Seeds.swap_first h158) (Seeds.swap_first h7) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h131))
    (fun h159 => Seeds.unit6 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r374 m) h43 (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL20 (r248 m) h25 (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t2304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.five0 (r240 m) h7 h80 (Seeds.swap_first h123) h184)
    (fun h185 => ctx.cL140 m h0 h7 h43 h123 h185)

theorem t2305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t2303 ctx m h0 h7 h17 h25 h32 h43 h64 h80 h123 h131 h138)
    (fun h33 => t2304 ctx m h0 h7 h25 h33 h43 h64 h80 h123 h131)
    (fun h34 => ctx.cL140 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h25) h34)
    (fun h35 => Seeds.five0 (r1728 m) (Seeds.swap_last (Seeds.swap_first h7)) h17 (Seeds.swap_last (Seeds.swap_first h25)) h35)

theorem t2306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => L29 ctx (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h64) (Seeds.swap_last h138) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t2305 ctx m h0 h7 h17 h25 h43 h64 h80 h123 h131 h138)

theorem t2307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => L29 ctx (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7))
    (fun h100 => Seeds.six13 (r1560 m) h128 (Seeds.swap_last h17) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_last h83) h43 h100 h123)
    (fun h101 => Seeds.unit60 (r1351 m) (Seeds.swap_last h17) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => L29 ctx (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h64) (Seeds.swap_last h138) (Seeds.swap_first h7))
    (fun h128 => t2307 ctx m h0 h7 h17 h25 h43 h64 h83 h123 h128 h138)
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit66 (r249 m) h83 h131 (Seeds.swap_first h123) (Seeds.swap_first h64))

theorem t2309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t2306 ctx m h0 h7 h17 h25 h43 h64 h80 h123 h138)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL70 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_first h138) h0 (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h83 => t2308 ctx m h0 h7 h17 h25 h43 h64 h83 h123 h138)

theorem t2310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t2302 ctx m h0 h7 h16 h25 h43 h64 h123 h138)
    (fun h17 => t2309 ctx m h0 h7 h17 h25 h43 h64 h123 h138)

theorem t2311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => t2310 ctx m h0 h7 h25 h43 h64 h123 h138)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L136 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h138 : W138 m) : False :=
  t2311 ctx m h0 h7 h25 h43 h64 h138

theorem t2312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit92 (r3512 m) h161 h33 h126 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h141))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => t2312 ctx m h0 h7 h25 h33 h46 h79 h98 h126 h161)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL20 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => Seeds.six42 (r3128 m) (Seeds.swap_last h123) (Seeds.swap_last h161) (Seeds.swap_last h131) h0 (Seeds.swap_first h64) (Seeds.swap_first h33) (Seeds.swap_last h25))

theorem t2314 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => L213 ctx (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h181)) h25 (Seeds.swap_first h123))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL20 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => t2314 ctx m h7 h25 h46 h65 h98 h123 h131 h138 h161)

theorem t2316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h98 : W98 m) (h123 : W123 m) (h141 : W141 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit92 (r3512 m) h161 h33 h126 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h141))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL20 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t2317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2316 ctx m h0 h7 h25 h33 h98 h123 h141 h161 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t2315 ctx m h0 h7 h25 h33 h46 h65 h98 h123 h138 h161)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t2317 ctx m h0 h7 h25 h33 h65 h98 h123 h141 h161)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => t2313 ctx m h0 h7 h25 h33 h46 h64 h79 h98 h123 h161)
    (fun h65 => t2318 ctx m h0 h7 h25 h33 h46 h65 h79 h98 h123 h161)

theorem t2320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h46 : W46 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six5 (r4046 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h15 => ctx.cL119 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h79 h123 h161)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit60 (r3528 m) (Seeds.swap_last h123) h17 h35)

theorem t2321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL20 (r248 m) h25 (Seeds.swap_last h32) (Seeds.swap_last h161))
    (fun h33 => t2319 ctx m h0 h7 h25 h33 h46 h79 h98 h123 h161)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t2320 ctx m h0 h7 h25 h35 h46 h79 h98 h123 h161)

theorem t2322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h79 : W79 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t2321 ctx m h0 h7 h25 h46 h79 h98 h123 h161)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h79 : W79 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t2322 ctx m h0 h7 h25 h46 h79 h98 h161)
    (fun h99 => Seeds.five13 (r732 m) (Seeds.swap_first h0) h46 h25 (Seeds.swap_first h161) h99)
    (fun h100 => ctx.cL15 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h100 h46 (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem L27 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h79 : W79 m) (h161 : W161 m) : False :=
  t2323 ctx m h0 h7 h25 h46 h79 h161

theorem t2324 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => ctx.cL119 (r1736 m) (Seeds.swap_last h123) h181 (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46))
    (fun h182 => Seeds.six25 (r200 m) h17 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h7) (Seeds.swap_first h46) h80 h182)
    (fun h183 => ctx.cL47 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_first h17) (Seeds.swap_last h183) h25)
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => Seeds.unit66 (r1231 m) (Seeds.swap_first h25) (Seeds.swap_first h80) (Seeds.swap_first h185) h159)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L29 ctx, L34 ctx, L213 ctx, L19 ctx, L208 ctx, L136 ctx, L27 ctx, t2324 ctx⟩

end SevenDirections.Checked.B28
