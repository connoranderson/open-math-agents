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

/-! Conditional deductions for the seven-point chord proof, block 56. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B55

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL194 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W158 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL77 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W123 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL33 : ∀ m : Model G, W0 m → W7 m → W32 m → W125 m → W140 m → W180 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL257 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W125 m → W141 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL215 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W183 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL267 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W80 m → W126 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL129 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → W130 m → False
  cL245 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W69 m → W123 m → W131 m → False
  cL196 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W141 m → W156 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL285 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W79 m → W126 m → False
  cL207 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W63 m → W83 m → W157 m → False
  cL259 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W61 m → W120 m → W160 m → False
  cL54 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W81 m → W130 m → W140 m → False
  cL284 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W96 m → W125 m → W182 m → False
  ct4347 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W66 m → W79 m → W98 m → W125 m → W130 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL198 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W125 m → W130 m → W185 m → False
  cL307 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W96 m → W125 m → W182 m → False
  cL79 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W66 m → W127 m → W180 m → False
  cL228 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W80 m → W123 m → W143 m → False
  cL95 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W127 m → W138 m → W182 m → False
  cL250 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W80 m → W124 m → W143 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL149 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W47 m → W64 m → W130 m → False
  ct4423 : ∀ m : Model G, W0 m → W7 m → W26 m → W33 m → W42 m → W66 m → W98 m → W130 m → W141 m → False

theorem t4348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.ct4347 m h0 h7 h14 h26 h31 h66 h79 h98 h125 h130 h185)
    (fun h99 => ctx.cL276 (r158 m) h66 h61 h0 h79 h99 (Seeds.swap_first h185))
    (fun h100 => ctx.cL124 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 h66 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h130)) h7)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4348 ctx m h0 h7 h14 h26 h31 h61 h66 h79 h125 h130 h185)
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => ctx.cL165 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_first h61) (Seeds.swap_last h79))
    (fun h34 => ctx.cL291 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_last h130) (Seeds.swap_last h125))
    (fun h35 => ctx.cL49 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h79) (Seeds.swap_first h35) h61 (Seeds.swap_first h130))

theorem t4350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six66 (r4082 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h61))
    (fun h99 => ctx.cK54 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h99 (Seeds.swap_first h69) (Seeds.swap_last h185) h79)
    (fun h100 => ctx.cL172 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t4349 ctx m h0 h7 h14 h26 h61 h66 h79 h125 h130 h185)
    (fun h67 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => ctx.cL11 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_last h79) (Seeds.swap_first h0))
    (fun h69 => t4350 ctx m h0 h7 h14 h26 h61 h69 h79 h125 h130 h185)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL257 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h79) (Seeds.swap_first h0) (Seeds.swap_first h61))

theorem t4352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL173 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h63) h79 h130)
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => ctx.cL129 (r1478 m) (Seeds.swap_first h66) h63 h0 h79 (Seeds.swap_first h185) (Seeds.swap_last h130) (Seeds.swap_first h33))
    (fun h34 => ctx.cL291 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_last h130) (Seeds.swap_last h125))
    (fun h35 => ctx.cL166 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t4353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t4352 ctx m h0 h7 h14 h63 h66 h79 h125 h130 h138 h185)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL33 (r396 m) h79 (Seeds.swap_last h7) h96 (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h125)) h130)
    (fun h141 => ctx.cL98 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h130) (Seeds.swap_first h79) h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))

theorem t4354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t4353 ctx m h0 h7 h14 h63 h66 h79 h96 h125 h130 h185)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six66 (r3360 m) h185 (Seeds.swap_first h125) (Seeds.swap_last h63) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h66))
    (fun h99 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h100 => ctx.cL152 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h100) (Seeds.swap_first h79))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL33 (r396 m) h79 (Seeds.swap_last h7) h96 (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h125)) h130)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h99 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h100 => ctx.cL152 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h100) (Seeds.swap_first h79))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL143 (r902 m) h138 (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t4355 ctx m h0 h7 h14 h26 h63 h79 h125 h130 h140 h185)
    (fun h141 => ctx.cL98 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h130) (Seeds.swap_first h79) h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))

theorem t4357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t4354 ctx m h0 h7 h14 h26 h63 h66 h79 h125 h130 h185)
    (fun h67 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => ctx.cL11 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_last h79) (Seeds.swap_first h0))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t4356 ctx m h0 h7 h14 h26 h63 h71 h79 h125 h130 h185)

theorem t4358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4351 ctx m h0 h7 h14 h26 h61 h79 h125 h130 h185)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t4357 ctx m h0 h7 h14 h26 h63 h79 h125 h130 h185)
    (fun h64 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL190 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141) (Seeds.swap_first h7))
    (fun h157 => ctx.cL259 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h157)) h130 (Seeds.swap_first h0))
    (fun h158 => ctx.cL51 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h158)) h130)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL134 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_first h185) (Seeds.swap_first h160) (Seeds.swap_first h0))
    (fun h161 => ctx.cL20 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130))

theorem t4360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h66 : W66 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit107 (r681 m) h185 (Seeds.swap_first h138) h66 (Seeds.swap_last h26) (Seeds.swap_first h16))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t4359 ctx m h0 h7 h16 h79 h125 h130 h141 h185)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))

theorem t4361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t4360 ctx m h0 h7 h16 h26 h66 h79 h125 h130 h185)
    (fun h67 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => ctx.cL11 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_last h79) (Seeds.swap_first h0))
    (fun h69 => ctx.cL243 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125) (Seeds.swap_last h26))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4358 ctx m h0 h7 h14 h26 h79 h125 h130 h185)
    (fun h15 => Seeds.five40 (r870 m) (Seeds.swap_first h0) h130 h15 (Seeds.swap_first h26) h185)
    (fun h16 => t4361 ctx m h0 h7 h16 h26 h79 h125 h130 h185)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  t4362 ctx m h0 h7 h26 h79 h125 h130 h185

theorem t4363 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h83 : W83 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit52 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h96 h33)
    (fun h46 => ctx.cL143 (r2576 m) (Seeds.swap_last h125) h182 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h68 : W68 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => Seeds.six86 (r3008 m) (Seeds.swap_last h7) (Seeds.swap_last h35) h96 (Seeds.swap_last h68) (Seeds.swap_last (Seeds.swap_first h0)) h15)
    (fun h16 => ctx.cL278 m h0 h7 h16 h26 h96 h125)
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t4363 ctx m h7 h26 h33 h83 h96 h125 h182)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => t4364 ctx m h0 h7 h26 h35 h63 h68 h96 h125)

theorem t4366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t4365 ctx m h0 h7 h26 h63 h68 h83 h96 h125 h182)
    (fun h64 => ctx.cL285 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h68) (Seeds.swap_first h125))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL284 m h0 h7 h26 h66 h96 h125 h182)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => t4366 ctx m h0 h7 h26 h68 h83 h96 h125 h182)
    (fun h69 => ctx.cL282 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h7) (Seeds.swap_first h69) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem L307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  t4367 ctx m h0 h7 h26 h83 h96 h125 h182

theorem t4368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) (h141 : W141 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL62 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h15 => Seeds.five36 (r246 m) (Seeds.swap_last h0) h98 h15 (Seeds.swap_last h161) (Seeds.swap_first h141))
    (fun h16 => ctx.cL233 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h16) h7)
    (fun h17 => ctx.cL207 (r126 m) h7 h0 h17 h66 h28 h35 h180)

theorem t4369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r992 m) h127 h138 (Seeds.swap_first h180))
    (fun h139 => ctx.cL8 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_first h66) (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h140 => ctx.cL143 (r1086 m) h28 h7 (Seeds.swap_last h140) (Seeds.swap_last h98) (Seeds.swap_first h180))
    (fun h141 => t4368 ctx m h0 h7 h28 h35 h66 h98 h127 h141 h161 h180)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL215 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h159) h66 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h28) h7)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t4369 ctx m h0 h7 h28 h35 h66 h98 h127 h161 h180)

theorem t4371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => ctx.cL8 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h127) (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => t4370 ctx m h0 h7 h28 h35 h66 h98 h127 h180)
    (fun h99 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem L79 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h127 : W127 m) (h180 : W180 m) : False :=
  t4371 ctx m h0 h7 h28 h35 h66 h127 h180

theorem t4372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h16 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h17 => Seeds.six86 (r720 m) (Seeds.swap_last h17) h65 h123 h181 h66 h80)

theorem t4373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit111 (r3509 m) h143 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h127) (Seeds.swap_first h65) (Seeds.swap_first h42) (Seeds.swap_last h66))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL3 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_first h66) (Seeds.swap_last h143))

theorem t4374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => t4372 ctx m h0 h7 h28 h65 h66 h80 h123 h181)
    (fun h182 => t4373 ctx m h0 h7 h42 h65 h66 h123 h143 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five0 (r240 m) h7 h80 (Seeds.swap_first h123) h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t4374 ctx m h0 h7 h28 h42 h65 h66 h80 h123 h143)
    (fun h43 => ctx.cL194 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h66))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL77 m h0 h7 h28 h46 h80 h123)
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t4376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t4375 ctx m h0 h7 h28 h65 h66 h80 h123 h143)

theorem L228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h143 : W143 m) : False :=
  t4376 ctx m h0 h7 h28 h66 h80 h123 h143

theorem t4377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h125 : W125 m) (h127 : W127 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL68 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h0 (Seeds.swap_first h127) (Seeds.swap_last h32) h28)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)

theorem t4378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL233 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h138) (Seeds.swap_first h160) (Seeds.swap_first h0) h63)
    (fun h17 => t4377 ctx m h0 h7 h17 h28 h32 h63 h125 h127 h182)

theorem t4379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL122 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t4378 ctx m h0 h7 h28 h32 h63 h125 h127 h138 h160 h182)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL196 (r26 m) (Seeds.swap_last h0) h31 h28 h7 h125 h160 (Seeds.swap_last h138))
    (fun h32 => t4379 ctx m h0 h7 h28 h32 h125 h127 h138 h160 h182)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h34) h127)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t4381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h63 : W63 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL141 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_first h161) (Seeds.swap_first h43))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL165 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) h43 (Seeds.swap_last (Seeds.swap_first h182)) h63)
    (fun h17 => ctx.cL310 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h35)) h28)

theorem t4382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h96 : W96 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t4381 ctx m h0 h7 h28 h35 h43 h63 h127 h138 h161 h182)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t4382 ctx m h0 h7 h28 h35 h43 h96 h125 h127 h138 h161 h182)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit59 (r940 m) h99 (Seeds.swap_last h138) h43 h127 (Seeds.swap_first h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t4384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => ctx.cL3 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h138 h32)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h34) h127)
    (fun h35 => t4383 ctx m h0 h7 h28 h35 h43 h125 h127 h138 h161 h182)

theorem t4385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit73 (r1949 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h7) (Seeds.swap_first h46) (Seeds.swap_last h96) h28)
    (fun h97 => ctx.cL84 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h161 (Seeds.swap_last h7) (Seeds.swap_last h46) (Seeds.swap_first h97) (Seeds.swap_last h35))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.six49 (r3984 m) h7 h125 (Seeds.swap_first h182) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit74 (r710 m) (Seeds.swap_first h46) h28 (Seeds.swap_first h100) (Seeds.swap_last h125))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t4386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit111 (r2830 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) h182 (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h32 => ctx.cL3 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h138 h32)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h34) h127)
    (fun h35 => t4385 ctx m h0 h7 h28 h35 h46 h125 h161 h182)

theorem t4387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t4384 ctx m h0 h7 h28 h43 h125 h127 h138 h161 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t4386 ctx m h0 h7 h28 h46 h125 h127 h138 h161 h182)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t4380 ctx m h0 h7 h28 h125 h127 h138 h160 h182)
    (fun h161 => t4387 ctx m h0 h7 h28 h125 h127 h138 h161 h182)

theorem L95 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  t4388 ctx m h0 h7 h28 h125 h127 h138 h182

theorem t4389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h42 : W42 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL258 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h129))
    (fun h158 => ctx.cL126 m h0 h7 h29 h124 h143 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL270 m h0 h7 h15 h29 h124 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h42 : W42 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t4389 ctx m h0 h7 h15 h29 h42 h61 h80 h124 h129 h143)
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL11 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h131))

theorem t4391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h42 : W42 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4390 ctx m h0 h7 h15 h29 h42 h61 h80 h124 h143)
    (fun h62 => ctx.cK54 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h124)
    (fun h63 => ctx.cL188 (r126 m) h7 h0 (Seeds.swap_first h15) h63 h42 h124 (Seeds.swap_last h143))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit72 (r2116 m) h80 (Seeds.swap_last (Seeds.swap_first h157)) h42 h124 h17)
    (fun h158 => ctx.cL126 m h0 h7 h29 h124 h143 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit60 (r1377 m) h160 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4393 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h97 => ctx.cL286 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h80) h42 (Seeds.swap_first h63) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL54 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) h80 (Seeds.swap_first h67) (Seeds.swap_last h160) (Seeds.swap_last h101))

theorem t4394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.five32 (r1920 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h80) h124 (Seeds.swap_first h160) h29)
    (fun h67 => t4393 ctx m h7 h17 h29 h42 h63 h67 h80 h124 h143 h160)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => ctx.cL111 (r126 m) h7 h0 h80 h71 h124 (Seeds.swap_last h143))

theorem t4395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL238 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last h143) h80 (Seeds.swap_first h156) (Seeds.swap_first h42))
    (fun h157 => Seeds.unit72 (r2116 m) h80 (Seeds.swap_last (Seeds.swap_first h157)) h42 h124 h17)
    (fun h158 => ctx.cL126 m h0 h7 h29 h124 h143 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t4394 ctx m h0 h7 h17 h29 h42 h63 h80 h124 h143 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4392 ctx m h0 h7 h17 h29 h42 h61 h80 h124 h143)
    (fun h62 => ctx.cK54 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h124)
    (fun h63 => t4395 ctx m h0 h7 h17 h29 h42 h63 h80 h124 h143)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h42 : W42 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t4391 ctx m h0 h7 h15 h29 h42 h80 h124 h143)
    (fun h16 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h17 => t4396 ctx m h0 h7 h17 h29 h42 h80 h124 h143)

theorem L250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h42 : W42 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  t4397 ctx m h0 h7 h29 h42 h80 h124 h143

theorem t4398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit111 (r3564 m) (Seeds.swap_first h97) (Seeds.swap_last h44) (Seeds.swap_first h33) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h63)) h17)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit60 (r2069 m) h139 h33 (Seeds.swap_first h99))
    (fun h100 => ctx.cL60 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 (Seeds.swap_last h0) (Seeds.swap_last h44) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h101 => Seeds.five21 (r1152 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h33) h101 (Seeds.swap_last h63))

theorem t4399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.six31 (r3048 m) (Seeds.swap_last (Seeds.swap_first h0)) h156 (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h34) (Seeds.swap_last h17) (Seeds.swap_first h8))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL233 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h160 => Seeds.six15 (r3728 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h121) (Seeds.swap_first h101) (Seeds.swap_first h160) (Seeds.swap_first h44) h28 (Seeds.swap_first h182) h8)
    (fun h161 => Seeds.unit107 (r3576 m) (Seeds.swap_first h17) (Seeds.swap_last h67) (Seeds.swap_first h8) h161 (Seeds.swap_last h63))

theorem t4400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit72 (r1404 m) (Seeds.swap_first h25) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h63)) h139 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t4399 ctx m h0 h8 h17 h28 h34 h44 h63 h67 h81 h101 h121 h139 h182)
    (fun h29 => ctx.cL69 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) h182 (Seeds.swap_first h8) (Seeds.swap_last h44) (Seeds.swap_first h139))

theorem t4401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.six67 (r3674 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h121) (Seeds.swap_last h78) (Seeds.swap_last (Seeds.swap_first h182)) h8 (Seeds.swap_last h67))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t4400 ctx m h0 h8 h17 h34 h44 h63 h67 h81 h101 h121 h139 h182)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t4402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h121 : W121 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.six19 (r84 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h121) h8 (Seeds.swap_last h97) h34 h63)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL64 m h0 h8 h17 h34 h63 h99)
    (fun h100 => ctx.cL60 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 (Seeds.swap_last h0) (Seeds.swap_last h44) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h101 => t4401 ctx m h0 h8 h17 h34 h44 h63 h67 h101 h121 h139 h182)

theorem t4403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h121 => t4402 ctx m h0 h8 h17 h34 h44 h63 h67 h121 h139 h182)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.unit59 (r831 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124) h34 h8)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t4404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t4398 ctx m h0 h8 h17 h33 h44 h63 h67 h139)
    (fun h34 => t4403 ctx m h0 h8 h17 h34 h44 h63 h67 h139 h182)
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h78 : W78 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.six16 (r1880 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h67) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h121 => Seeds.six67 (r3674 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h121) (Seeds.swap_last h78) (Seeds.swap_last (Seeds.swap_first h182)) h8 (Seeds.swap_last h67))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL121 (r386 m) (Seeds.swap_last h8) h78 (Seeds.swap_first h65) (Seeds.swap_last h44) h17 (Seeds.swap_last h123))
    (fun h124 => ctx.cL267 (r386 m) (Seeds.swap_last h8) h78 (Seeds.swap_first h65) (Seeds.swap_last h44) h17 h67 (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t4406 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.six64 (r24 m) h25 h33 h97 h65 h67 (Seeds.swap_last h0))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.six25 (r972 m) (Seeds.swap_first h25) h65 h121 h8 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.six16 (r1880 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h67) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h121 => t4407 ctx m h0 h8 h34 h65 h67 h97 h121)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit100 (r2741 m) h97 (Seeds.swap_first h17) h65 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h124 => Seeds.unit59 (r831 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124) h34 h8)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t4409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t4406 ctx m h0 h8 h33 h65 h67 h97 h139)
    (fun h34 => t4408 ctx m h0 h8 h17 h34 h44 h65 h67 h97 h182)
    (fun h35 => ctx.cL245 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 h97 (Seeds.swap_last h0) (Seeds.swap_first h182) (Seeds.swap_first h17) h81)

theorem t4410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.six16 (r1880 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h67) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h121 => Seeds.six25 (r972 m) (Seeds.swap_first h25) h65 h121 h8 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.five22 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h124 => Seeds.six52 (r3614 m) h8 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h124) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_first h101))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t4411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.six66 (r782 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h126) (Seeds.swap_first h123) (Seeds.swap_last h139) h8 h28 (Seeds.swap_first h65))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.five21 (r3602 m) (Seeds.swap_first h44) (Seeds.swap_last h139) (Seeds.swap_first h131) h0 (Seeds.swap_first h65))

theorem t4412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.six16 (r1880 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h67) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h121 => Seeds.six25 (r60 m) h28 (Seeds.swap_last h121) h0 (Seeds.swap_first h65) h8 (Seeds.swap_last h139))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t4411 ctx m h0 h8 h17 h28 h44 h65 h67 h123 h139)
    (fun h124 => Seeds.six52 (r3614 m) h8 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h124) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_first h101))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t4413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t4410 ctx m h0 h8 h17 h25 h44 h65 h67 h81 h101 h182)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL68 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h65)) h67 h101 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h28 => t4412 ctx m h0 h8 h17 h28 h44 h65 h67 h81 h101 h139 h182)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t4409 ctx m h0 h8 h17 h44 h65 h67 h81 h97 h139 h182)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL60 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 (Seeds.swap_last h0) (Seeds.swap_last h44) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h101 => t4413 ctx m h0 h8 h17 h44 h65 h67 h81 h101 h139 h182)

theorem t4415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => t4405 ctx m h0 h8 h17 h44 h65 h67 h78 h139 h182)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t4414 ctx m h0 h8 h17 h44 h65 h67 h81 h139 h182)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL8 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h83))

theorem t4416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h67 : W67 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit60 (r1329 m) h44 h60 (Seeds.swap_first h182))
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t4404 ctx m h0 h8 h17 h44 h63 h67 h139 h182)
    (fun h64 => Seeds.unit66 (r867 m) h44 h182 (Seeds.swap_last h64) h8)
    (fun h65 => t4415 ctx m h0 h8 h17 h44 h65 h67 h139 h182)

theorem L175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h67 : W67 m) (h139 : W139 m) (h182 : W182 m) : False :=
  t4416 ctx m h0 h8 h17 h44 h67 h139 h182

theorem t4417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h123 : W123 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.six38 m h97 h67 h25 h184 h14 h64 h33 h0 h123)
    (fun h98 => Seeds.six33 (r3684 m) (Seeds.swap_first h82) (Seeds.swap_last h25) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => ctx.cL14 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t4418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t4417 ctx m h0 h14 h25 h33 h47 h64 h67 h82 h123 h130 h184)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h123 : W123 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r879 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h64) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h67 => t4418 ctx m h0 h7 h14 h25 h33 h47 h64 h67 h123 h130 h184)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six86 (r3062 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h130) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h70 => Seeds.unit60 (r1405 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL179 (r246 m) h25 (Seeds.swap_last h0) h71 h47 (Seeds.swap_first h123))

theorem t4420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => ctx.cL117 m h0 h7 h14 h33 h47 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => t4419 ctx m h0 h7 h14 h25 h33 h47 h64 h123 h130 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t4421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => ctx.cL11 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h14) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => t4420 ctx m h0 h7 h14 h25 h33 h47 h64 h123 h130)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L149 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) : False :=
  t4421 ctx m h0 h7 h14 h25 h33 h47 h64 h130

theorem t4422 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.six76 (r170 m) h180 h33 (Seeds.swap_last h66) h141 h26 (Seeds.swap_last h98) h130 (Seeds.swap_last h7) h42)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit59 (r820 m) h183 (Seeds.swap_last (Seeds.swap_first h42)) h141 h33 h7)
    (fun h184 => ctx.cL151 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h141) (Seeds.swap_first h98) (Seeds.swap_first h121))
    (fun h185 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)

theorem t4423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h98 : W98 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.six1 (r300 m) (Seeds.swap_last (Seeds.swap_first h141)) h120 (Seeds.swap_last h26) h66 h42 (Seeds.swap_last h7))
    (fun h121 => t4422 ctx m h7 h26 h33 h42 h66 h98 h121 h130 h141)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL82 (r368 m) h26 h42 (Seeds.swap_last h98) h33 (Seeds.swap_first h125) (Seeds.swap_first h130))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L198 ctx, L307 ctx, L79 ctx, L228 ctx, L95 ctx, L250 ctx, L175 ctx, L149 ctx, t4423 ctx⟩

end SevenDirections.Checked.B55
