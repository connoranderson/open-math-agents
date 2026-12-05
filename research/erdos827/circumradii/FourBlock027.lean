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
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 28. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B27

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL304 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W43 m → W83 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL262 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W100 m → False
  cL193 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W157 m → False
  cL194 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W158 m → False
  ct2172 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W96 m → W157 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL127 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W182 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  ct2242 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W44 m → W81 m → W120 m → W142 m → False
  ct2246 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W35 m → W44 m → W81 m → W120 m → W127 m → W142 m → False
  ct2247 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W44 m → W66 m → W81 m → W127 m → W142 m → False

theorem t2173 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h96 : W96 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL300 (r2522 m) h29 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h157) (Seeds.swap_first h43) h143)

theorem t2174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h70 => ctx.cL74 (r1758 m) (Seeds.swap_last h129) (Seeds.swap_last h70) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h96 : W96 m) (h129 : W129 m) (h143 : W143 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL165 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_last h143) (Seeds.swap_last h33) (Seeds.swap_first h96))
    (fun h121 => t2174 ctx m h0 h16 h29 h33 h64 h96 h121 h129)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t2176 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h96 : W96 m) (h143 : W143 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t2175 ctx m h0 h7 h16 h29 h33 h64 h96 h129 h143 h157)
    (fun h130 => ctx.cL143 (r302 m) h96 (Seeds.swap_first h64) (Seeds.swap_last h0) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t2177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h64 : W64 m) (h96 : W96 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL70 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h29) (Seeds.swap_first h64) h138 (Seeds.swap_last h0))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t2176 ctx m h0 h7 h16 h29 h33 h64 h96 h143 h157)

theorem t2178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h96 : W96 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t2173 ctx m h7 h16 h29 h43 h63 h96 h157)
    (fun h64 => t2177 ctx m h0 h7 h16 h29 h33 h43 h64 h96 h157)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t2179 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h43 : W43 m) (h96 : W96 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.five13 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h157) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h96))
    (fun h33 => t2178 ctx m h0 h7 h16 h29 h33 h43 h96 h157)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cK54 (r2220 m) (Seeds.swap_first h96) h29 h35 (Seeds.swap_first h157) (Seeds.swap_last h43))

theorem t2180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h96 : W96 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.ct2172 m h0 h7 h16 h27 h43 h96 h157)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => t2179 ctx m h0 h7 h16 h29 h43 h96 h157)

theorem L158 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h96 : W96 m) (h157 : W157 m) : False :=
  t2180 ctx m h0 h7 h16 h43 h96 h157

theorem t2181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch7 m
    (fun h42 => ctx.cL194 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h42))
    (fun h43 => ctx.cL193 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h43))
    (fun h44 => ctx.cL88 (r126 m) h7 h0 h63 h44 h122)
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL89 (r126 m) h7 h0 h63 h47 h122)

theorem t2182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.six35 (r1760 m) (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h32)) h182 (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h81 => t2181 ctx m h0 h7 h16 h29 h63 h67 h81 h122)
    (fun h82 => ctx.cL6 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h83 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)

theorem t2183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL262 (r1860 m) h181 (Seeds.swap_last h63) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h182 => t2182 ctx m h0 h7 h16 h29 h32 h63 h67 h101 h122 h156 h182)
    (fun h183 => Seeds.five0 (r446 m) (Seeds.swap_last h67) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h184 => ctx.cL74 (r1022 m) h156 (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h185 => Seeds.unit60 (r607 m) h16 (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t2184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t2183 ctx m h0 h7 h16 h29 h32 h63 h67 h101 h122 h156)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL145 (r126 m) h7 h0 h63 h35 h122)

theorem t2185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => t2184 ctx m h0 h7 h16 h29 h63 h67 h101 h122 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => ctx.cL262 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL140 (r126 m) h7 h0 h67 h122 h160)
    (fun h161 => ctx.cL260 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h67))

theorem t2186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => ctx.cL305 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h98 h29 (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL304 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h100 h29 (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h101 => t2185 ctx m h0 h7 h16 h29 h63 h67 h101 h122)

theorem t2187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t2186 ctx m h0 h7 h16 h29 h63 h67 h122)

theorem L43 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h67 : W67 m) (h122 : W122 m) : False :=
  t2187 ctx m h0 h7 h16 h63 h67 h122

theorem t2188 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h96 : W96 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.six1 (r1574 m) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h7) h129 h81 h63)
    (fun h130 => Seeds.unit61 (r1414 m) (Seeds.swap_first h130) (Seeds.swap_last h33) h16 (Seeds.swap_last h66) (Seeds.swap_first h96))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t2189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h81 : W81 m) (h96 : W96 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t2188 ctx m h0 h7 h16 h29 h33 h63 h66 h81 h96 h184)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit61 (r2086 m) (Seeds.swap_first h184) (Seeds.swap_last h81) h70 (Seeds.swap_last h96) (Seeds.swap_first h43))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.five6 (r3270 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h184) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h81 => t2189 ctx m h0 h7 h16 h29 h33 h43 h63 h81 h96 h184)
    (fun h82 => ctx.cL3 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)

theorem t2191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL262 (r1860 m) h181 (Seeds.swap_last h63) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h182 => ctx.cL20 (r1136 m) (Seeds.swap_last h122) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => Seeds.six5 (r2162 m) h43 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h122) h183 h29 (Seeds.swap_first h33))
    (fun h184 => t2190 ctx m h0 h7 h16 h29 h33 h43 h63 h96 h122 h184)
    (fun h185 => Seeds.unit60 (r607 m) h16 (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t2192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t2191 ctx m h0 h7 h16 h29 h33 h43 h63 h96 h122 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL254 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => ctx.cL45 (r2522 m) h29 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t2193 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h33 : W33 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => t2192 ctx m h0 h7 h16 h29 h33 h43 h63 h96 h122)
    (fun h44 => ctx.cL88 (r126 m) h7 h0 h63 h44 h122)
    (fun h45 => Seeds.five41 (r440 m) h96 (Seeds.swap_first h45) (Seeds.swap_first h33) h0 (Seeds.swap_first h122))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL89 (r126 m) h7 h0 h63 h47 h122)

theorem t2194 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.five35 (r902 m) h122 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h32) (Seeds.swap_first h96))
    (fun h33 => t2193 ctx m h0 h7 h16 h29 h33 h63 h96 h122)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL145 (r126 m) h7 h0 h63 h35 h122)

theorem t2195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t2194 ctx m h0 h7 h16 h29 h63 h96 h122)

theorem L78 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) : False :=
  t2195 ctx m h0 h7 h16 h63 h96 h122

theorem t2196 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h81 : W81 m) (h122 : W122 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => ctx.cL152 (r1112 m) h122 h138 h160 (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL115 (r126 m) h7 h0 h63 h122 h142)
    (fun h143 => ctx.cL151 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h63)) h143 (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2197 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h122 : W122 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.five37 (r902 m) h122 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h80))
    (fun h81 => t2196 ctx m h0 h7 h16 h29 h63 h81 h122 h160)
    (fun h82 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)

theorem t2198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h122 : W122 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t2197 ctx m h0 h7 h16 h29 h63 h122 h160)

theorem L192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h122 : W122 m) (h160 : W160 m) : False :=
  t2198 ctx m h0 h7 h16 h63 h122 h160

theorem t2199 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL74 (r902 m) h138 h122 (Seeds.swap_first h0) (Seeds.swap_last h182) (Seeds.swap_last h63))
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six35 (r4044 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => ctx.cL115 (r126 m) h7 h0 h63 h122 h142)
    (fun h143 => Seeds.six87 (r3324 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h156) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h143) (Seeds.swap_last h101))

theorem t2200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => t2199 ctx m h0 h7 h16 h29 h45 h63 h80 h101 h122 h156 h182)
    (fun h81 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)

theorem t2201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.six86 (r1446 m) (Seeds.swap_last h16) (Seeds.swap_first h29) h122 h156 h42 h32)
    (fun h43 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h44 => ctx.cL88 (r126 m) h7 h0 h63 h44 h122)
    (fun h45 => t2200 ctx m h0 h7 h16 h29 h45 h63 h101 h122 h156 h182)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL89 (r126 m) h7 h0 h63 h47 h122)

theorem t2202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL160 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h122) (Seeds.swap_first h182))
    (fun h32 => t2201 ctx m h0 h7 h16 h29 h32 h63 h101 h122 h156 h182)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL145 (r126 m) h7 h0 h63 h35 h122)

theorem t2203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h101 : W101 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t2202 ctx m h0 h7 h16 h29 h63 h101 h122 h156 h182)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1136 m) (Seeds.swap_last h122) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => L192 ctx m h0 h7 h16 h63 h122 h160)
    (fun h161 => ctx.cL90 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => L78 ctx m h0 h7 h16 h63 h96 h122)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => ctx.cL20 (r1730 m) (Seeds.swap_last h63) h182 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => t2203 ctx m h0 h7 h16 h29 h63 h101 h122 h182)

theorem t2205 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t2204 ctx m h0 h7 h16 h29 h63 h122 h182)

theorem L127 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h63 : W63 m) (h122 : W122 m) (h182 : W182 m) : False :=
  t2205 ctx m h0 h7 h16 h63 h122 h182

theorem t2206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h143 : W143 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL270 (r1850 m) (Seeds.swap_last h64) h180 (Seeds.swap_last (Seeds.swap_first h125)) h80 (Seeds.swap_last h100) h42)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.six46 (r3926 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL117 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h100 h64 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL8 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h142 => ctx.cL15 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h7))
    (fun h143 => t2206 ctx m h0 h7 h16 h26 h31 h42 h64 h66 h80 h100 h125 h143 h157)

theorem t2208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => t2207 ctx m h0 h7 h16 h26 h31 h42 h64 h66 h80 h100 h125 h131 h157)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit111 (r4246 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h70 => ctx.cL20 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t2208 ctx m h0 h7 h16 h26 h31 h42 h64 h80 h100 h125 h131 h157)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r679 m) h47 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t2210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h131 : W131 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six1 (r132 m) (Seeds.swap_last h157) (Seeds.swap_last h125) h0 h79 h31 h26)
    (fun h80 => t2209 ctx m h0 h7 h16 h26 h31 h64 h80 h100 h125 h131 h157)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL20 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h83 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => Seeds.five32 (r396 m) (Seeds.swap_last h7) (Seeds.swap_first h64) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h157)) h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h131 => t2210 ctx m h0 h7 h16 h26 h31 h64 h100 h125 h131 h157)

theorem t2212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => t2211 ctx m h0 h7 h16 h26 h31 h64 h100 h125 h157)
    (fun h158 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit52 (r4158 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h26)))

theorem t2213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.six5 (r1286 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL20 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h83 => Seeds.unit6 (r1152 m) (Seeds.swap_last h139) h16 h83)

theorem t2214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit107 (r610 m) h126 h125 (Seeds.swap_last h67) (Seeds.swap_last h42) h64)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.five6 (r3962 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h26))
    (fun h130 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h131 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.five7 (r312 m) (Seeds.swap_last h32) h66 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h180)) h125)
    (fun h67 => t2214 ctx m h0 h7 h16 h26 h32 h42 h64 h67 h100 h125 h141)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five37 (r72 m) h32 h26 h69 (Seeds.swap_first h100) h141)
    (fun h70 => ctx.cL20 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.six72 (r170 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h7) h79 h42 h141 h64 h26)
    (fun h127 => ctx.cL143 (r2654 m) h100 h66 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.five6 (r3962 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h26))
    (fun h130 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h131 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => t2216 ctx m h0 h7 h16 h26 h32 h42 h64 h66 h79 h100 h125 h141)
    (fun h67 => Seeds.six42 (r4032 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h16) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five37 (r72 m) h32 h26 h69 (Seeds.swap_first h100) h141)
    (fun h70 => ctx.cL20 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h141 : W141 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six87 m h161 h32 h16 h42 h64 h182 h80 h66 h7)
    (fun h67 => Seeds.six64 (r86 m) h32 h16 (Seeds.swap_last h67) (Seeds.swap_first h100) (Seeds.swap_last h80) (Seeds.swap_last h42))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five37 (r72 m) h32 h26 h69 (Seeds.swap_first h100) h141)
    (fun h70 => ctx.cL20 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2217 ctx m h0 h7 h16 h26 h32 h42 h64 h79 h100 h125 h141)
    (fun h80 => t2218 ctx m h0 h7 h16 h26 h32 h42 h64 h80 h100 h141 h161 h182)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL20 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h83 => Seeds.six86 (r2360 m) (Seeds.swap_last (Seeds.swap_first h32)) h141 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h42)))

theorem t2220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t2215 ctx m h0 h7 h16 h26 h32 h42 h64 h100 h125 h141 h161 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t2219 ctx m h0 h7 h16 h26 h32 h42 h64 h100 h125 h141 h161 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t2213 ctx m h0 h7 h16 h26 h42 h64 h100 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t2220 ctx m h0 h7 h16 h26 h32 h42 h64 h100 h125 h141 h161)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t2221 ctx m h0 h7 h16 h26 h32 h42 h64 h100 h125 h161)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.six53 (r3074 m) h161 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h7) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => ctx.cL20 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => t2222 ctx m h0 h7 h16 h26 h32 h64 h100 h125 h161)

theorem t2224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2212 ctx m h0 h7 h16 h26 h31 h64 h100 h125)
    (fun h32 => t2223 ctx m h0 h7 h16 h26 h32 h64 h100 h125)
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h26 => t2224 ctx m h0 h7 h16 h26 h64 h100 h125)
    (fun h27 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t2225 ctx m h0 h7 h16 h64 h100 h125

theorem t2226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) (h183 : W183 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL3 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.six60 (r3746 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h81) h28 (Seeds.swap_first h142) (Seeds.swap_first h0) (Seeds.swap_first h131) (Seeds.swap_last h97))
    (fun h29 => Seeds.five13 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h156) (Seeds.swap_first h44) (Seeds.swap_last h29) (Seeds.swap_last h97))

theorem t2227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL3 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h26 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h29 => Seeds.six31 (r168 m) (Seeds.swap_last (Seeds.swap_first h120)) h81 h66 (Seeds.swap_first h29) (Seeds.swap_last h142) (Seeds.swap_last h131) h0)

theorem t2228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => t2227 ctx m h0 h7 h16 h66 h81 h101 h120 h131 h142 h156)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL66 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) (Seeds.swap_last h0) (Seeds.swap_last h81) h142)
    (fun h70 => ctx.cK63 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t2226 ctx m h0 h7 h16 h44 h81 h97 h120 h131 h142 h156 h183)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.six52 (r3746 m) (Seeds.swap_first h0) (Seeds.swap_last h31) (Seeds.swap_first h100) h61 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_first h44))
    (fun h101 => t2228 ctx m h0 h7 h16 h44 h61 h81 h101 h120 h131 h142 h156 h183)

theorem t2230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h131 : W131 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL6 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.five13 (r1946 m) h142 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h185) h61 (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.six52 (r3746 m) (Seeds.swap_first h0) (Seeds.swap_last h31) (Seeds.swap_first h100) h61 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_first h44))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2230 ctx m h0 h7 h16 h31 h44 h61 h66 h131 h142 h185)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL66 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) (Seeds.swap_last h0) (Seeds.swap_last h81) h142)
    (fun h70 => Seeds.six73 m h31 h185 h156 h7 h120 h70 h81)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL15 (r2000 m) (Seeds.swap_last h142) (Seeds.swap_last h180) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => t2229 ctx m h0 h7 h16 h31 h44 h61 h81 h120 h131 h142 h156 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => t2231 ctx m h0 h7 h16 h31 h44 h61 h81 h120 h131 h142 h156 h185)

theorem t2233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL3 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h26 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h27 => Seeds.unit66 (r2953 m) (Seeds.swap_last h120) (Seeds.swap_last h66) (Seeds.swap_last h31) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.six31 (r168 m) (Seeds.swap_last (Seeds.swap_first h120)) h81 h66 (Seeds.swap_first h29) (Seeds.swap_last h142) (Seeds.swap_last h131) h0)

theorem t2234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => t2233 ctx m h0 h7 h16 h31 h66 h81 h120 h131 h142 h157)
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL66 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) (Seeds.swap_last h0) (Seeds.swap_last h81) h142)
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL20 (r314 m) (Seeds.swap_last h31) h97 h157)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h100 => Seeds.six52 (r3746 m) (Seeds.swap_first h0) (Seeds.swap_last h31) (Seeds.swap_first h100) h61 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_first h44))
    (fun h101 => t2234 ctx m h0 h7 h16 h31 h44 h81 h101 h120 h131 h142 h157)

theorem t2236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => t2232 ctx m h0 h7 h16 h31 h44 h61 h81 h120 h131 h142 h156)
    (fun h157 => t2235 ctx m h0 h7 h16 h31 h44 h61 h81 h120 h131 h142 h157)
    (fun h158 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL15 (r494 m) h44 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h142))
    (fun h160 => ctx.cL20 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 h160)
    (fun h161 => ctx.cL70 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_first h161) (Seeds.swap_last h81) h120)

theorem t2237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h183 : W183 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL3 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => Seeds.six60 (r3746 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h81) h28 (Seeds.swap_first h142) (Seeds.swap_first h0) (Seeds.swap_first h131) (Seeds.swap_last h97))
    (fun h29 => Seeds.six10 (r1812 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h120)) h0 h81 (Seeds.swap_first h183) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h29) (Seeds.swap_last h63))

theorem t2238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h63 : W63 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.five13 (r482 m) h44 (Seeds.swap_last h66) (Seeds.swap_first h101) h63 (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL66 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) (Seeds.swap_last h0) (Seeds.swap_last h81) h142)
    (fun h70 => Seeds.unit52 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t2237 ctx m h0 h7 h16 h31 h63 h81 h97 h120 h131 h142 h183)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t2238 ctx m h0 h7 h16 h44 h63 h81 h101 h120 h131 h142 h183)

theorem t2240 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => t2239 ctx m h0 h7 h16 h31 h44 h63 h81 h120 h131 h142 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL219 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h0 h185 (Seeds.swap_last h44))

theorem t2241 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2236 ctx m h0 h7 h16 h31 h44 h61 h81 h120 h131 h142)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t2240 ctx m h0 h7 h16 h31 h44 h63 h81 h120 h131 h142)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.five37 m h7 h44 h65 h81 h131)

theorem t2242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.five0 (r180 m) (Seeds.swap_last h44) (Seeds.swap_last h31) (Seeds.swap_last h142) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => t2241 ctx m h0 h7 h16 h31 h44 h81 h120 h131 h142)

theorem t2243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL186 (r1998 m) (Seeds.swap_last h142) (Seeds.swap_last h81) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h67 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL24 (r872 m) h120 h127 h142 (Seeds.swap_first h7) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit6 (r1730 m) h180 h81 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t2243 ctx m h0 h7 h16 h44 h81 h101 h120 h127 h142 h157 h180)

theorem t2245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL214 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h156) (Seeds.swap_last h120))
    (fun h157 => t2244 ctx m h0 h7 h16 h35 h44 h81 h120 h127 h142 h157 h180)
    (fun h158 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => ctx.cL20 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 h160)
    (fun h161 => ctx.cL70 (r1874 m) (Seeds.swap_last h81) h180 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h161))

theorem t2246 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => t2245 ctx m h0 h7 h16 h27 h35 h44 h81 h120 h127 h142 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL260 (r872 m) h120 h127 (Seeds.swap_first h0) h142 h183 (Seeds.swap_last h81))
    (fun h184 => Seeds.six52 (r3918 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h185 => ctx.cL231 (r872 m) h120 h127 (Seeds.swap_first h0) h142 (Seeds.swap_first h7) h185)

theorem t2247 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h81 : W81 m) (h127 : W127 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.five17 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h66 h99 h81)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L158 ctx, L43 ctx, L78 ctx, L192 ctx, L127 ctx, L302 ctx, t2242 ctx, t2246 ctx, t2247 ctx⟩

end SevenDirections.Checked.B27
