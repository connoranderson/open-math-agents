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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 54. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B53

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL183 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W100 m → W156 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL31 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W126 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL137 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W158 m → W181 m → False
  cL33 : ∀ m : Model G, W0 m → W7 m → W32 m → W125 m → W140 m → W180 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL83 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W130 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL283 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W121 m → W139 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  ct4197 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W64 m → W79 m → W100 m → W127 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL63 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W100 m → W180 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL271 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W125 m → W138 m → W182 m → False
  cL67 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W120 m → W130 m → W159 m → False
  cL259 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W61 m → W120 m → W160 m → False
  cL200 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W65 m → W120 m → False
  ct4272 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → W121 m → W139 m → False
  ct4273 : ∀ m : Model G, W0 m → W17 m → W33 m → W63 m → W80 m → W121 m → W139 m → W159 m → False

theorem t4198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL246 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_first h100) (Seeds.swap_last h25) (Seeds.swap_first h16))
    (fun h26 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h27 => ctx.cL14 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit92 (r2801 m) (Seeds.swap_first h31) (Seeds.swap_last h16) (Seeds.swap_last h45) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h29))

theorem t4199 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.ct4197 m h0 h7 h16 h31 h64 h79 h100 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => t4198 ctx m h0 h7 h16 h31 h45 h64 h66 h79 h100 h130)
    (fun h131 => Seeds.six19 (r3806 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h66)))

theorem t4200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h131 : W131 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.six70 (r2310 m) h131 (Seeds.swap_first h121) (Seeds.swap_last h16) h45 h158 (Seeds.swap_last h100) (Seeds.swap_last h65))
    (fun h159 => ctx.cL47 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_last h100) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.five13 (r726 m) (Seeds.swap_first h0) h45 h31 h161 h100)

theorem t4201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h100 : W100 m) (h121 : W121 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit100 (r2397 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h65) (Seeds.swap_last h16))
    (fun h131 => t4200 ctx m h0 h16 h31 h45 h65 h100 h121 h131 h180)

theorem t4202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.six66 (r1574 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_first h7) h26)
    (fun h121 => t4201 ctx m h0 h16 h31 h45 h65 h66 h100 h121 h180)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL246 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_first h100) (Seeds.swap_last h25) (Seeds.swap_first h16))
    (fun h26 => t4202 ctx m h0 h7 h16 h26 h31 h45 h65 h66 h79 h100 h180)
    (fun h27 => ctx.cL14 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL50 (r158 m) h66 h61 h0 h79 (Seeds.swap_first h16) h100 (Seeds.swap_last h180))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => t4199 ctx m h0 h7 h16 h31 h45 h64 h66 h79 h100 h180)
    (fun h65 => t4203 ctx m h0 h7 h16 h31 h45 h65 h66 h79 h100 h180)

theorem t4205 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit92 (r3585 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h61)) h180 (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cL20 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => ctx.cL147 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last h100) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t4206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => t4204 ctx m h0 h7 h16 h31 h45 h66 h79 h100 h180)
    (fun h67 => ctx.cL11 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h67) (Seeds.swap_last h0) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t4205 ctx m h7 h16 h45 h70 h79 h100 h180)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.six66 (r1574 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_first h7) h26)
    (fun h121 => Seeds.unit72 (r1372 m) h32 (Seeds.swap_last (Seeds.swap_first h180)) h66 h121 h16)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h124 => ctx.cL37 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) h180 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h79) (Seeds.swap_last h32))
    (fun h125 => ctx.cL137 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h45) (Seeds.swap_last h0) h7 h125)

theorem t4208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL246 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_first h100) (Seeds.swap_last h25) (Seeds.swap_first h16))
    (fun h26 => t4207 ctx m h0 h7 h16 h26 h32 h45 h65 h66 h79 h100 h180)
    (fun h27 => ctx.cL14 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h131 : W131 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL50 (r158 m) h66 h61 h0 h79 (Seeds.swap_first h16) h100 (Seeds.swap_last h180))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.six19 (r3806 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h65 => t4208 ctx m h0 h7 h16 h32 h45 h65 h66 h79 h100 h180)

theorem t4210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit61 (r693 m) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h127)) h180)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => t4209 ctx m h0 h7 h16 h32 h45 h66 h79 h100 h131 h180)

theorem t4211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => t4210 ctx m h0 h7 h16 h32 h45 h66 h79 h100 h180)
    (fun h67 => ctx.cL11 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h67) (Seeds.swap_last h0) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t4205 ctx m h7 h16 h45 h70 h79 h100 h180)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4206 ctx m h0 h7 h16 h31 h45 h79 h100 h180)
    (fun h32 => t4211 ctx m h0 h7 h16 h32 h45 h79 h100 h180)
    (fun h33 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L63 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h180 : W180 m) : False :=
  t4212 ctx m h0 h7 h16 h45 h79 h100 h180

theorem t4213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit6 (r1838 m) h124 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.five21 (r2888 m) (Seeds.swap_first h43) (Seeds.swap_last h158) (Seeds.swap_first h124) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h159 => ctx.cL20 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t4214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => Seeds.six11 (r2216 m) (Seeds.swap_last h7) h42 (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h27) (Seeds.swap_last h0))
    (fun h43 => t4213 ctx m h0 h27 h35 h43 h70 h124 h126)
    (fun h44 => ctx.cL31 m h0 h7 h27 h44 h124 h126)
    (fun h45 => Seeds.unit83 (r2765 m) h126 h45 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))

theorem t4215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL188 (r26 m) (Seeds.swap_last h0) h31 h27 h16 h61 h126 h124)
    (fun h32 => ctx.cL290 (r876 m) h126 (Seeds.swap_first h0) h124 (Seeds.swap_first h32) (Seeds.swap_last h70) (Seeds.swap_first h61))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t4214 ctx m h0 h7 h16 h27 h35 h61 h70 h124 h126)

theorem t4216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => ctx.cL233 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_first h44) (Seeds.swap_last h156) (Seeds.swap_first h70) h61)
    (fun h157 => Seeds.unit6 (r1838 m) h124 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.five21 (r392 m) h79 h70 h0 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL103 m h0 h7 h16 h28 h126 h160)
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t4217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => t4216 ctx m h0 h7 h16 h28 h44 h61 h70 h79 h99 h124 h126)
    (fun h100 => Seeds.five36 (r4128 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h61) h0)
    (fun h101 => Seeds.unit60 (r1344 m) h124 h70 h101)

theorem t4218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => t4217 ctx m h0 h7 h16 h28 h44 h61 h70 h79 h124 h126 h142)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))

theorem t4219 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))

theorem t4220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => t4218 ctx m h0 h7 h16 h28 h61 h70 h79 h124 h126 h142)
    (fun h143 => t4219 ctx m h7 h16 h28 h79 h124 h126 h143)

theorem t4221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit100 (r221 m) h16 h124 h44 (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => ctx.cL8 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.five36 (r4128 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h61) h0)
    (fun h101 => Seeds.unit60 (r1344 m) h124 h70 h101)

theorem t4222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t4221 ctx m h0 h7 h16 h44 h61 h70 h81 h124 h126 h142)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))

theorem t4223 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h43 => Seeds.six11 (r374 m) h143 (Seeds.swap_first h124) (Seeds.swap_first h70) h43 (Seeds.swap_last h7) (Seeds.swap_first h81))
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))

theorem t4224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => t4222 ctx m h0 h7 h16 h28 h61 h70 h81 h124 h126 h142)
    (fun h143 => t4223 ctx m h7 h16 h28 h70 h81 h124 h126 h143)

theorem t4225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4220 ctx m h0 h7 h16 h28 h61 h70 h79 h124 h126)
    (fun h80 => ctx.cL60 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h124) (Seeds.swap_first h28))
    (fun h81 => t4224 ctx m h0 h7 h16 h28 h61 h70 h81 h124 h126)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL160 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h61))

theorem t4226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.five17 (r3750 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h0) h124 h26)
    (fun h27 => t4215 ctx m h0 h7 h16 h27 h61 h70 h124 h126)
    (fun h28 => t4225 ctx m h0 h7 h16 h28 h61 h70 h124 h126)
    (fun h29 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))

theorem L105 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  t4226 ctx m h0 h7 h16 h61 h70 h124 h126

theorem t4227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six5 (r252 m) h125 h61 h45 (Seeds.swap_last h79) (Seeds.swap_last h26) (Seeds.swap_last h0))
    (fun h80 => ctx.cL8 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h80) (Seeds.swap_first h61))
    (fun h81 => ctx.cL47 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h26) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL17 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h61 : W61 m) (h66 : W66 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h45 => t4227 ctx m h0 h7 h16 h26 h45 h61 h125 h127 h138 h182)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL47 (r158 m) h66 h61 h0 (Seeds.swap_first h47) h182)

theorem t4229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h61 : W61 m) (h66 : W66 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL8 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h80) (Seeds.swap_first h61))
    (fun h81 => Seeds.six5 (r1832 m) (Seeds.swap_first h43) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL17 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t4229 ctx m h0 h7 h16 h43 h61 h66 h127 h138 h182)
    (fun h44 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL47 (r158 m) h66 h61 h0 (Seeds.swap_first h47) h182)

theorem t4231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => t4228 ctx m h0 h7 h16 h26 h61 h66 h125 h127 h138 h182)
    (fun h27 => ctx.cL46 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h7) (Seeds.swap_first h125) (Seeds.swap_last h27) (Seeds.swap_last h182))
    (fun h28 => t4230 ctx m h0 h7 h16 h28 h61 h66 h127 h138 h182)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t4232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t4231 ctx m h0 h7 h16 h61 h66 h125 h127 h138 h182)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL57 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_first h66) (Seeds.swap_last h125) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h7))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL42 (r3902 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125))

theorem t4233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h81 : W81 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL247 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h0)) h138 (Seeds.swap_first h7))
    (fun h157 => Seeds.five37 (r1974 m) (Seeds.swap_last h69) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h61) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL122 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127))
    (fun h161 => ctx.cL189 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h161 h138 (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h81 : W81 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => ctx.cL47 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h26) (Seeds.swap_last h81))
    (fun h27 => ctx.cL46 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h7) (Seeds.swap_first h125) (Seeds.swap_last h27) (Seeds.swap_last h182))
    (fun h28 => t4233 ctx m h0 h7 h28 h61 h69 h81 h125 h127 h138 h182)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t4235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL283 (r170 m) (Seeds.swap_last h7) h79 h61 h16 h69 (Seeds.swap_first h138) (Seeds.swap_last h182))
    (fun h80 => ctx.cL8 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h80) (Seeds.swap_first h61))
    (fun h81 => t4234 ctx m h0 h7 h16 h61 h69 h81 h125 h127 h138 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL17 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL247 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h0)) h138 (Seeds.swap_first h7))
    (fun h157 => Seeds.six42 (r1164 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h131))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r3446 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t4237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t4235 ctx m h0 h7 h16 h61 h69 h125 h127 h138 h182)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t4236 ctx m h0 h7 h61 h69 h125 h131 h138 h182)

theorem t4238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t4232 ctx m h0 h7 h16 h61 h66 h125 h138 h182)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t4237 ctx m h0 h7 h16 h61 h69 h125 h138 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  t4238 ctx m h0 h7 h16 h61 h125 h138 h182

theorem t4239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h43 : W43 m) (h61 : W61 m) (h69 : W69 m) (h80 : W80 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL74 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL213 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h43) h184 (Seeds.swap_first h80))
    (fun h185 => ctx.cL237 (r26 m) (Seeds.swap_last h0) h31 h16 h43 h139 (Seeds.swap_last (Seeds.swap_first h185)))

theorem t4240 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h43 : W43 m) (h69 : W69 m) (h80 : W80 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4239 ctx m h0 h7 h16 h31 h43 h61 h69 h80 h120 h130 h139 h159)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL165 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h31) h120 h64)
    (fun h65 => Seeds.unit73 (r1132 m) h139 h130 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65) (Seeds.swap_last h80) (Seeds.swap_first h69))

theorem t4241 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h43 : W43 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t4240 ctx m h0 h7 h16 h31 h43 h69 h80 h120 h130 h139 h159)
    (fun h81 => Seeds.unit60 (r1373 m) h159 (Seeds.swap_first h69) (Seeds.swap_first h81))
    (fun h82 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => ctx.cL31 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h0) (Seeds.swap_first h120))

theorem t4242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r26 m) (Seeds.swap_last h0) h31 (Seeds.swap_last h42) h159)
    (fun h43 => t4241 ctx m h0 h7 h16 h31 h43 h69 h120 h130 h139 h159)
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))

theorem t4243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4242 ctx m h0 h7 h16 h31 h69 h120 h130 h139 h159)
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit61 (r2044 m) h139 h130 (Seeds.swap_first h120) h159 (Seeds.swap_first h35))

theorem t4244 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL277 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h143) (Seeds.swap_last h159) (Seeds.swap_last h96) h120)
    (fun h97 => Seeds.five37 (r2400 m) (Seeds.swap_first h61) h184 (Seeds.swap_last h28) h97 (Seeds.swap_last h16))
    (fun h98 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL3 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h26 => ctx.cL244 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_first h120) (Seeds.swap_last h26))
    (fun h27 => ctx.cL161 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) h184 (Seeds.swap_first h120) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h28 => t4244 ctx m h16 h28 h61 h120 h130 h143 h159 h184)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t4246 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4245 ctx m h0 h7 h16 h61 h69 h120 h130 h143 h159 h184)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL296 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) h0 (Seeds.swap_first h159))
    (fun h65 => Seeds.unit66 (r489 m) h65 (Seeds.swap_first h143) (Seeds.swap_first h130) (Seeds.swap_first h69))

theorem t4247 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL83 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h120) (Seeds.swap_last h159))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t4246 ctx m h0 h7 h16 h69 h120 h130 h143 h159 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t4243 ctx m h0 h7 h16 h69 h120 h130 h139 h159)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit60 (r628 m) h69 h141 h159)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => t4247 ctx m h0 h7 h16 h69 h120 h130 h143 h159)

theorem L67 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  t4248 ctx m h0 h7 h16 h69 h120 h130 h159

theorem t4249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h61 : W61 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL98 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h120) h14 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h15 => ctx.cL66 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h160)) h15 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL33 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h17)) h26 h120 (Seeds.swap_last (Seeds.swap_first h61)))

theorem t4250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL276 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) h34 (Seeds.swap_last h160))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL251 m h0 h7 h26 h34 h44 h120)
    (fun h45 => t4249 ctx m h0 h7 h26 h34 h45 h61 h120 h160)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL258 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) h34 h47 (Seeds.swap_first h120))

theorem t4251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t4250 ctx m h0 h7 h26 h34 h61 h98 h120 h160)
    (fun h99 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem L259 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h120 : W120 m) (h160 : W160 m) : False :=
  t4251 ctx m h0 h7 h26 h34 h61 h120 h160

theorem t4252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => ctx.cK55 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26) (Seeds.swap_first h46))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit92 (r601 m) h26 (Seeds.swap_last h156) h120 (Seeds.swap_first h101) h35 h7)

theorem t4253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t4252 ctx m h0 h7 h26 h35 h46 h65 h120 h139 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL294 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_first h159) (Seeds.swap_first h26) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem t4254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h70 : W70 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit66 (r295 m) (Seeds.swap_first h15) (Seeds.swap_first h156) (Seeds.swap_last h184) h70)
    (fun h157 => Seeds.six6 (r2402 m) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h143)) h184 (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_first h7) h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL297 (r24 m) (Seeds.swap_last h0) h26 h35 h70 h120 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem t4255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit107 (r638 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) (Seeds.swap_last h26) h66 h46)
    (fun h67 => Seeds.six49 (r3128 m) h35 (Seeds.swap_first h15) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) h67 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h68 => Seeds.six42 (r2666 m) (Seeds.swap_last (Seeds.swap_first h68)) h65 (Seeds.swap_last h79) (Seeds.swap_last h15) (Seeds.swap_last h35) h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => t4254 ctx m h0 h7 h15 h26 h35 h46 h65 h70 h120 h143 h184)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t4256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.six19 (r3288 m) (Seeds.swap_first h15) h35 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h79) (Seeds.swap_first h180) (Seeds.swap_last h46))
    (fun h181 => L63 ctx (r3180 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h46)) h35)
    (fun h182 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t4255 ctx m h0 h7 h15 h26 h35 h46 h65 h79 h120 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h80 : W80 m) (h101 : W101 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit107 (r638 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) (Seeds.swap_last h26) h66 h46)
    (fun h67 => Seeds.six49 (r3128 m) h35 (Seeds.swap_first h15) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) h67 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => ctx.cL16 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70) (Seeds.swap_last h0))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t4258 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL225 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h96) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t4257 ctx m h0 h15 h26 h35 h46 h65 h80 h101 h120 h143)

theorem t4259 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4256 ctx m h0 h7 h15 h26 h35 h46 h65 h79 h120 h143)
    (fun h80 => t4258 ctx m h0 h15 h26 h35 h46 h65 h80 h120 h143)
    (fun h81 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4260 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h96 : W96 m) (h120 : W120 m) (h128 : W128 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => L63 ctx (r3180 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h46)) h35)
    (fun h182 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit92 (r1390 m) h120 h65 (Seeds.swap_last h184) h7 (Seeds.swap_first h26) (Seeds.swap_last h128))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => t4260 ctx m h7 h26 h35 h46 h65 h96 h120 h128 h143)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL74 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h17) (Seeds.swap_last h26) (Seeds.swap_last h0))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.six1 (r3000 m) h68 (Seeds.swap_last h35) (Seeds.swap_first h26) h143 (Seeds.swap_first h65) h101)

theorem t4262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t4261 ctx m h0 h7 h17 h26 h35 h46 h65 h68 h120 h128 h143)
    (fun h129 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t4263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit107 (r638 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h143) (Seeds.swap_last h26) h66 h46)
    (fun h67 => ctx.cL183 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h67) (Seeds.swap_first h0))
    (fun h68 => t4262 ctx m h0 h7 h17 h26 h35 h46 h65 h68 h120 h143)
    (fun h69 => Seeds.unit6 (r1758 m) (Seeds.swap_last h69) (Seeds.swap_last h17) (Seeds.swap_last h35))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t4264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => t4259 ctx m h0 h7 h15 h26 h35 h46 h65 h120 h143)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t4263 ctx m h0 h7 h17 h26 h35 h46 h65 h120 h143)

theorem t4265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t4253 ctx m h0 h7 h26 h35 h46 h65 h120 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL229 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h46) (Seeds.swap_first h141) (Seeds.swap_last h0))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => t4264 ctx m h0 h7 h26 h35 h46 h65 h120 h143)

theorem L200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h120 : W120 m) : False :=
  t4265 ctx m h0 h7 h26 h35 h46 h65 h120

theorem t4266 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit83 (r3554 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h159) (Seeds.swap_first h96) (Seeds.swap_last h46))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.five11 (r30 m) (Seeds.swap_last h0) h7 h46 (Seeds.swap_first h63) h100)
    (fun h101 => Seeds.unit100 (r3832 m) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h121))

theorem t4267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t4266 ctx m h0 h7 h26 h46 h63 h80 h121 h159)
    (fun h160 => Seeds.unit107 (r2872 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last h0))
    (fun h161 => ctx.cL270 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) h161 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h63))

theorem t4268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL154 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_first h63) h46 h15 (Seeds.swap_last h160))
    (fun h99 => ctx.cL270 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 (Seeds.swap_last h83) h46 (Seeds.swap_first h99))
    (fun h100 => Seeds.five11 (r30 m) (Seeds.swap_last h0) h7 h46 (Seeds.swap_first h63) h100)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t4269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => t4268 ctx m h0 h7 h15 h26 h31 h46 h63 h83 h160)
    (fun h161 => ctx.cL3 (r254 m) h31 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t4270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.six47 (r324 m) (Seeds.swap_first h63) (Seeds.swap_last h26) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h96) (Seeds.swap_first h46) (Seeds.swap_last h7))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL270 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 (Seeds.swap_last h83) h46 (Seeds.swap_first h99))
    (fun h100 => Seeds.five11 (r30 m) (Seeds.swap_last h0) h7 h46 (Seeds.swap_first h63) h100)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t4271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4269 ctx m h0 h7 h15 h26 h31 h46 h63 h83 h121 h139)
    (fun h32 => t4270 ctx m h0 h7 h15 h26 h32 h46 h63 h83 h139)
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL143 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)) h83 h35 h15)

theorem t4272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t4267 ctx m h0 h7 h15 h26 h46 h63 h80 h121 h139)
    (fun h81 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h82 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h83 => t4271 ctx m h0 h7 h15 h26 h46 h63 h83 h121 h139)

theorem t4273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h63 : W63 m) (h80 : W80 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.six11 (r3078 m) (Seeds.swap_last h126) (Seeds.swap_last h33) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) (Seeds.swap_last h121))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL6 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129 (Seeds.swap_first h0))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL143 (r2406 m) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h131) h80 (Seeds.swap_first h139))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L63 ctx, L105 ctx, L271 ctx, L67 ctx, L259 ctx, L200 ctx, t4272 ctx, t4273 ctx⟩

end SevenDirections.Checked.B53
