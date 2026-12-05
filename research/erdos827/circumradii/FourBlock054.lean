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

/-! Conditional deductions for the seven-point chord proof, block 55. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B54

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL193 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W157 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL287 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W159 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL215 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W183 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL275 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W125 m → W143 m → False
  cL308 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W64 m → W120 m → W139 m → False
  cL273 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W80 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL153 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W66 m → W82 m → W96 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  ct4272 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → W121 m → W139 m → False
  ct4273 : ∀ m : Model G, W0 m → W17 m → W33 m → W63 m → W80 m → W121 m → W139 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL272 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W121 m → W139 m → False
  cL97 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W79 m → W129 m → W138 m → False
  cL295 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W156 m → W184 m → False
  cL54 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W81 m → W130 m → W140 m → False
  cL167 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W120 m → W143 m → False
  cL221 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W101 m → W120 m → W184 m → False
  cL169 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → W130 m → W140 m → False
  cL284 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W96 m → W125 m → W182 m → False
  ct4347 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W66 m → W79 m → W98 m → W125 m → W130 m → W185 m → False

theorem t4274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h131 : W131 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.five7 (r276 m) h66 (Seeds.swap_last h0) h181 (Seeds.swap_first h121) (Seeds.swap_last h159))
    (fun h67 => Seeds.six11 (r278 m) (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h46) h67 (Seeds.swap_last h0) (Seeds.swap_first h33))
    (fun h68 => ctx.cL215 (r3630 m) (Seeds.swap_first h68) (Seeds.swap_first h17) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h46) (Seeds.swap_last h181) (Seeds.swap_first h121))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.six17 (r3686 m) (Seeds.swap_first h71) (Seeds.swap_last h0) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t4275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.six11 (r3078 m) (Seeds.swap_last h126) (Seeds.swap_last h33) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) (Seeds.swap_last h121))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL6 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129 (Seeds.swap_first h0))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t4274 ctx m h0 h17 h26 h33 h46 h63 h83 h121 h131 h159 h181)

theorem t4276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL187 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_first h33) (Seeds.swap_first h46) (Seeds.swap_last h159) (Seeds.swap_first h181))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t4275 ctx m h0 h17 h26 h33 h46 h63 h83 h98 h121 h139 h159 h181)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.five11 (r30 m) (Seeds.swap_last h0) h7 h46 (Seeds.swap_first h63) h100)
    (fun h101 => ctx.cL233 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t4277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL124 (r126 m) h7 h0 h17 h63 h66 h46 (Seeds.swap_last h182))
    (fun h67 => ctx.cL233 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h7 h46 h67 h182)
    (fun h68 => Seeds.six68 (r1032 m) h159 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h139) h26 (Seeds.swap_first h63) (Seeds.swap_first h182) (Seeds.swap_last h128) h121 (Seeds.swap_last (Seeds.swap_first h68)) h46)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.six17 (r3686 m) (Seeds.swap_first h71) (Seeds.swap_last h0) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t4278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.six11 (r3078 m) (Seeds.swap_last h126) (Seeds.swap_last h33) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) (Seeds.swap_last h121))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => t4277 ctx m h0 h7 h17 h26 h33 h46 h63 h121 h128 h139 h159 h182)
    (fun h129 => ctx.cL6 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129 (Seeds.swap_first h0))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t4279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t4276 ctx m h0 h7 h17 h26 h33 h46 h63 h83 h121 h139 h159 h181)
    (fun h182 => t4278 ctx m h0 h7 h17 h26 h33 h46 h63 h121 h139 h159 h182)
    (fun h183 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t4280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.ct4273 m h0 h17 h33 h63 h80 h121 h139 h159)
    (fun h81 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h82 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h83 => t4279 ctx m h0 h7 h17 h26 h33 h46 h63 h83 h121 h139 h159)

theorem t4281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL286 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h121))
    (fun h33 => t4280 ctx m h0 h7 h17 h26 h33 h46 h63 h121 h139 h159)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL177 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h83 => ctx.cL186 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h17) (Seeds.swap_last h7))

theorem t4283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.six5 (r2648 m) (Seeds.swap_first h46) (Seeds.swap_last h160) (Seeds.swap_last h0) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t4282 ctx m h0 h7 h17 h26 h46 h63 h98 h121 h139 h160)
    (fun h99 => ctx.cL8 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.five11 (r30 m) (Seeds.swap_last h0) h7 h46 (Seeds.swap_first h63) h100)
    (fun h101 => Seeds.five21 (r1152 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h33) h101 (Seeds.swap_last h63))

theorem t4284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL273 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h17)) h31 h7 (Seeds.swap_last h121))
    (fun h32 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h33 => t4283 ctx m h0 h7 h17 h26 h33 h46 h63 h121 h139 h160)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL236 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h182 => Seeds.unit61 (r1334 m) h161 (Seeds.swap_last h121) h139 (Seeds.swap_last h182) (Seeds.swap_first h63))
    (fun h183 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t4286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t4281 ctx m h0 h7 h17 h26 h46 h63 h121 h139 h159)
    (fun h160 => t4284 ctx m h0 h7 h17 h26 h46 h63 h121 h139 h160)
    (fun h161 => t4285 ctx m h0 h26 h46 h63 h121 h139 h161)

theorem t4287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL182 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h14) h7 (Seeds.swap_last h121) (Seeds.swap_last h63))
    (fun h15 => ctx.ct4272 m h0 h7 h15 h26 h46 h63 h121 h139)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t4286 ctx m h0 h7 h17 h26 h46 h63 h121 h139)

theorem L272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) (h139 : W139 m) : False :=
  t4287 ctx m h0 h7 h26 h46 h63 h121 h139

theorem t4288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit61 (r671 m) (Seeds.swap_first h46) (Seeds.swap_last h79) (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h181))
    (fun h182 => ctx.cL312 (r1982 m) h182 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h183 => Seeds.six25 (r1586 m) h121 h157 (Seeds.swap_last (Seeds.swap_first h138)) h183 h129 h33)
    (fun h184 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t4289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h64 => t4288 ctx m h0 h7 h14 h33 h46 h64 h79 h121 h129 h138 h157)
    (fun h65 => ctx.cL117 (r1274 m) (Seeds.swap_last h46) (Seeds.swap_last h157) (Seeds.swap_last h138) (Seeds.swap_first h14) (Seeds.swap_first h129) (Seeds.swap_first h65))

theorem t4290 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => Seeds.six74 (r566 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h26) (Seeds.swap_last h79) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h0))
    (fun h67 => Seeds.unit100 (r2995 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h125) h14)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit100 (r945 m) h125 (Seeds.swap_last h70) h157 (Seeds.swap_last h46) (Seeds.swap_last h63))
    (fun h71 => Seeds.six67 (r1034 m) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h79) (Seeds.swap_first h129) (Seeds.swap_last h138) h71 h125)

theorem t4291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit100 (r4076 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h14) h125)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t4290 ctx m h0 h14 h26 h33 h46 h63 h79 h125 h129 h138 h157)
    (fun h64 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h65 => ctx.cL117 (r1274 m) (Seeds.swap_last h46) (Seeds.swap_last h157) (Seeds.swap_last h138) (Seeds.swap_first h14) (Seeds.swap_first h129) (Seeds.swap_first h65))

theorem t4292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t4289 ctx m h0 h7 h14 h26 h33 h46 h79 h121 h129 h138 h157)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t4291 ctx m h0 h7 h14 h26 h33 h46 h79 h125 h129 h138 h157)

theorem t4293 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t4292 ctx m h0 h7 h14 h26 h33 h46 h79 h129 h138 h157)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL297 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h129)) h157 (Seeds.swap_last h26) (Seeds.swap_first h14) (Seeds.swap_last h138))

theorem t4294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => t4293 ctx m h0 h7 h14 h26 h46 h79 h129 h138 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.five22 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h159 (Seeds.swap_last h138) (Seeds.swap_last h79))
    (fun h160 => ctx.cL265 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h46 h129 (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t4295 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h79 : W79 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2329 m) h66 h138 (Seeds.swap_last h46) (Seeds.swap_last h32))
    (fun h67 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit73 (r3317 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h79)) h71 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t4296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => Seeds.six74 (r566 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h26) (Seeds.swap_last h79) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h0))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.five22 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h159 (Seeds.swap_last h138) (Seeds.swap_last h79))
    (fun h160 => ctx.cL233 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last (Seeds.swap_first h0)) h125 h46 (Seeds.swap_last h79))
    (fun h161 => ctx.cL261 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h138) (Seeds.swap_last h33) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t4296 ctx m h0 h26 h33 h46 h66 h79 h125 h129 h138)
    (fun h67 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => ctx.cL78 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 (Seeds.swap_first h129) (Seeds.swap_last h138) (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit73 (r3317 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h79)) h71 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t4298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => t4295 ctx m h0 h17 h32 h46 h79 h125 h129 h138)
    (fun h33 => t4297 ctx m h0 h17 h26 h33 h46 h79 h125 h129 h138)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL160 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h26))

theorem t4299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL105 (r126 m) h7 h0 h17 h26 h46 h121 (Seeds.swap_first h138))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t4298 ctx m h0 h7 h17 h26 h46 h79 h125 h129 h138)

theorem t4300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4294 ctx m h0 h7 h14 h26 h46 h79 h129 h138)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t4299 ctx m h0 h7 h17 h26 h46 h79 h129 h138)

theorem L97 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) : False :=
  t4300 ctx m h0 h7 h26 h46 h79 h129 h138

theorem t4301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h120 : W120 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL254 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h64) h47 (Seeds.swap_last h0) (Seeds.swap_first h156))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL289 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h184 (Seeds.swap_last h98) h156)
    (fun h99 => ctx.cL287 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_first h99) (Seeds.swap_first h156))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t4302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t4301 ctx m h0 h7 h26 h47 h64 h120 h156 h184)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))

theorem L295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h156 : W156 m) (h184 : W184 m) : False :=
  t4302 ctx m h0 h7 h26 h47 h64 h156 h184

theorem t4303 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h130 : W130 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL177 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_first h130) h26 (Seeds.swap_last h120))
    (fun h121 => Seeds.unit6 (r2672 m) h160 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL143 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h130)) h125 (Seeds.swap_last (Seeds.swap_first h47)) h7)

theorem t4304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h160 => t4303 ctx m h0 h7 h14 h26 h33 h47 h130 h140 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h81 : W81 m) (h96 : W96 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit72 (r1336 m) (Seeds.swap_last h47) (Seeds.swap_last h66) (Seeds.swap_first h81) (Seeds.swap_first h0) (Seeds.swap_last h140))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => ctx.cL237 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h26))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL312 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h14) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h7))

theorem t4306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h81 : W81 m) (h100 : W100 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL68 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h47)) h26 (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h157 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit61 (r3540 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h159) (Seeds.swap_last h34) h0)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => t4305 ctx m h0 h7 h14 h26 h47 h81 h96 h130 h140)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h99 => ctx.cL66 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140) (Seeds.swap_first h99) (Seeds.swap_first h26))
    (fun h100 => t4306 ctx m h0 h14 h26 h34 h47 h81 h100 h140)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t4308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL165 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140) (Seeds.swap_first h26) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => t4304 ctx m h0 h7 h14 h26 h33 h47 h81 h130 h140)
    (fun h34 => t4307 ctx m h0 h7 h14 h26 h34 h47 h81 h130 h140)
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t4309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4308 ctx m h0 h7 h14 h26 h47 h81 h130 h140)
    (fun h15 => ctx.cL20 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L54 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  t4309 ctx m h0 h7 h26 h47 h81 h130 h140

theorem t4310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL142 m h0 h7 h26 h63 h100 h156)
    (fun h157 => Seeds.six66 (r722 m) (Seeds.swap_last (Seeds.swap_first h42)) h157 (Seeds.swap_first h143) h120 h7 h15 h82)
    (fun h158 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL8 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4310 ctx m h0 h7 h15 h26 h31 h42 h63 h82 h100 h120 h143)
    (fun h32 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t4312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t4311 ctx m h0 h7 h15 h26 h42 h63 h82 h100 h120 h143)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL20 (r1932 m) h82 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t4313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL142 m h0 h7 h26 h63 h100 h156)
    (fun h157 => Seeds.six16 (r2240 m) h100 (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_first h157) (Seeds.swap_first h120) (Seeds.swap_first h16))
    (fun h158 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL306 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h26)) h143 (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h160 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4314 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit60 (r2766 m) (Seeds.swap_last h26) (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => t4312 ctx m h0 h7 h15 h26 h63 h82 h100 h120 h143)
    (fun h16 => t4313 ctx m h0 h7 h16 h26 h63 h82 h100 h120 h143)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t4315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL6 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_last h0))
    (fun h99 => ctx.cL20 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h100 => t4314 ctx m h0 h7 h26 h63 h82 h100 h120 h143)
    (fun h101 => ctx.cL20 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem L167 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h120 : W120 m) (h143 : W143 m) : False :=
  t4315 ctx m h0 h7 h26 h63 h82 h120 h143

theorem t4316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL141 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h7) (Seeds.swap_first h156) (Seeds.swap_last h120))
    (fun h157 => ctx.cL153 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) h157 (Seeds.swap_last (Seeds.swap_first h0)) h184 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h63))
    (fun h158 => Seeds.five2 (r2474 m) h184 (Seeds.swap_first h63) (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL274 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last h35) h142 h159 h79)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t4317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.five2 (r1704 m) (Seeds.swap_first h120) h63 h184 h140)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => t4316 ctx m h0 h7 h15 h26 h35 h63 h79 h101 h120 h127 h142 h184)
    (fun h143 => Seeds.unit111 (r2157 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h26))

theorem t4318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL50 m h0 h7 h14 h26 h35 h63 h120)
    (fun h15 => t4317 ctx m h0 h7 h15 h26 h35 h63 h79 h101 h120 h127 h184)
    (fun h16 => Seeds.six19 (r86 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h120) h26 (Seeds.swap_last h79) h16 (Seeds.swap_first h63))
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => t4318 ctx m h0 h7 h26 h35 h63 h79 h101 h120 h127 h184)

theorem t4320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t4319 ctx m h0 h7 h26 h63 h79 h101 h120 h127 h184)
    (fun h128 => Seeds.unit59 (r937 m) (Seeds.swap_first h101) h120 h26 h128 (Seeds.swap_first h7))
    (fun h129 => Seeds.five35 (r1560 m) (Seeds.swap_first h7) h129 h79 h184 h101)
    (fun h130 => ctx.cL69 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h120) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t4321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.five2 (r1704 m) (Seeds.swap_first h120) h63 h184 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL22 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h142) h67 h0)
    (fun h143 => Seeds.six37 (r1490 m) (Seeds.swap_last h143) h63 (Seeds.swap_last (Seeds.swap_first h120)) h0 h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h184))

theorem t4322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL141 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h7) (Seeds.swap_first h156) (Seeds.swap_last h120))
    (fun h157 => t4321 ctx m h0 h7 h63 h67 h81 h120 h157 h184)
    (fun h158 => Seeds.five2 (r2474 m) h184 (Seeds.swap_first h63) (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL233 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t4323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h67 => t4322 ctx m h0 h7 h26 h63 h67 h81 h101 h120 h184)
    (fun h68 => Seeds.six26 (r1574 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h68 (Seeds.swap_first h101) h26)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r1688 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL59 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h7) (Seeds.swap_last h120) h71)

theorem t4324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h101 : W101 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4320 ctx m h0 h7 h26 h63 h79 h101 h120 h184)
    (fun h80 => ctx.cL8 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h184 h80)
    (fun h81 => t4323 ctx m h0 h7 h26 h63 h81 h101 h120 h184)
    (fun h82 => ctx.cL14 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h101 : W101 m) (h120 : W120 m) (h184 : W184 m) : False :=
  t4324 ctx m h0 h7 h26 h63 h101 h120 h184

theorem t4325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h99 => Seeds.unit52 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) h42 (Seeds.swap_first h33))
    (fun h100 => ctx.cL270 (r3320 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h185) (Seeds.swap_last h100) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL186 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h120) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => t4325 ctx m h0 h7 h14 h26 h33 h42 h120 h130 h140 h159 h185)

theorem t4327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r1301 m) (Seeds.swap_first h63) (Seeds.swap_last h140) h7 (Seeds.swap_last h156) (Seeds.swap_first h14))
    (fun h157 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => t4326 ctx m h0 h7 h14 h26 h33 h42 h63 h120 h130 h140 h159)
    (fun h160 => ctx.cL98 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h26) h120 (Seeds.swap_first h14) (Seeds.swap_last h140))
    (fun h161 => ctx.cL20 (r1592 m) (Seeds.swap_first h120) h130 h161)

theorem t4328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => t4327 ctx m h0 h7 h14 h26 h33 h42 h63 h120 h130 h140)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL209 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h45 h130 h120)
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL177 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_first h130) h26 (Seeds.swap_last h120))

theorem t4329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL49 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h31 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h33 => t4328 ctx m h0 h7 h14 h26 h33 h63 h120 h130 h140)
    (fun h34 => ctx.cL51 m h0 h7 h14 h26 h34 h63 h120)
    (fun h35 => ctx.cL50 m h0 h7 h14 h26 h35 h63 h120)

theorem t4330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4329 ctx m h0 h7 h14 h26 h63 h120 h130 h140)
    (fun h15 => Seeds.six64 (r722 m) h15 h7 h140 h130 h120 (Seeds.swap_first h0))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L169 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  t4330 ctx m h0 h7 h26 h63 h120 h130 h140

theorem t4331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL93 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h125 (Seeds.swap_first h66) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.six52 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h63) h66 (Seeds.swap_first h129) h26 (Seeds.swap_last h7) h96)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit60 (r679 m) h47 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t4332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.six72 (r852 m) h182 h15 (Seeds.swap_first h0) h34 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL70 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h45 h125 (Seeds.swap_last h96))
    (fun h46 => ctx.cL143 (r2576 m) (Seeds.swap_last h125) h182 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46))
    (fun h47 => t4331 ctx m h0 h7 h26 h34 h47 h63 h66 h96 h125 h182)

theorem t4333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h96 : W96 m) (h125 : W125 m) (h127 : W127 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => ctx.cL249 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35))
    (fun h158 => ctx.cL193 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) h182 (Seeds.swap_first h127) h158 (Seeds.swap_first h15))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h26))

theorem t4334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t4333 ctx m h0 h15 h26 h35 h63 h96 h125 h127 h182)
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.six52 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h63) h66 (Seeds.swap_first h129) h26 (Seeds.swap_last h7) h96)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t4335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.six13 (r62 m) h15 h7 (Seeds.swap_last h0) h26 (Seeds.swap_first h63) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)) h32)
    (fun h33 => Seeds.five2 (r272 m) h66 h96 (Seeds.swap_first h33) (Seeds.swap_first h15))
    (fun h34 => t4332 ctx m h0 h7 h15 h26 h34 h63 h66 h96 h125 h182)
    (fun h35 => t4334 ctx m h0 h7 h15 h26 h35 h63 h66 h96 h125 h182)

theorem t4336 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL20 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h46 => ctx.cL143 (r2576 m) (Seeds.swap_last h125) h182 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46))
    (fun h47 => Seeds.five2 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h26) h47 h17)

theorem t4337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL93 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h125 (Seeds.swap_first h66) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.six52 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h63) h66 (Seeds.swap_first h129) h26 (Seeds.swap_last h7) h96)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL213 (r126 m) h7 h0 h17 h34 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h131))

theorem t4338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit66 (r1023 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_first h32))
    (fun h33 => t4336 ctx m h7 h17 h26 h33 h96 h125 h182)
    (fun h34 => t4337 ctx m h0 h7 h17 h26 h34 h63 h66 h96 h125 h182)
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six5 (r1760 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h7) (Seeds.swap_first h66) h182)
    (fun h15 => t4335 ctx m h0 h7 h15 h26 h63 h66 h96 h125 h182)
    (fun h16 => ctx.cL278 m h0 h7 h16 h26 h96 h125)
    (fun h17 => t4338 ctx m h0 h7 h17 h26 h63 h66 h96 h125 h182)

theorem t4340 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.six11 (r2930 m) (Seeds.swap_last h0) h66 h138 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h7))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six13 (r368 m) (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h79) h42 (Seeds.swap_first h17) (Seeds.swap_last h140) (Seeds.swap_first h129) h96)
    (fun h141 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => Seeds.six7 (r1682 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h26) h79 (Seeds.swap_last h64) (Seeds.swap_first h7) (Seeds.swap_first h66) h17)

theorem t4341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => t4340 ctx m h0 h7 h17 h26 h42 h64 h66 h79 h96 h125 h129 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL275 (r126 m) h7 h0 h17 h64 h26 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h131))

theorem t4342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t4341 ctx m h0 h7 h17 h26 h42 h64 h66 h79 h96 h125 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit98 (r1001 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_last h45) h125 (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h46 => ctx.cL143 (r2576 m) (Seeds.swap_last h125) h182 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h7) (Seeds.swap_first h17))

theorem t4343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h15 => Seeds.six64 m h7 h15 h79 h64 h66 h0)
    (fun h16 => ctx.cL278 m h0 h7 h16 h26 h96 h125)
    (fun h17 => t4342 ctx m h0 h7 h17 h26 h64 h66 h79 h96 h125 h182)

theorem t4344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4343 ctx m h0 h7 h26 h64 h66 h79 h96 h125 h182)
    (fun h80 => ctx.cL308 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h80 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26 h96)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL68 (r3924 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h64) h0)

theorem t4345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t4339 ctx m h0 h7 h26 h63 h66 h96 h125 h182)
    (fun h64 => t4344 ctx m h0 h7 h26 h64 h66 h96 h125 h182)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  t4345 ctx m h0 h7 h26 h66 h96 h125 h182

theorem t4346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h66 : W66 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL179 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h98) h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six1 (r78 m) (Seeds.swap_last (Seeds.swap_first h185)) h141 h14 h26 (Seeds.swap_last h66) (Seeds.swap_last h79))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))

theorem t4347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h66 : W66 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t4346 ctx m h0 h7 h14 h26 h66 h79 h98 h125 h130 h156 h185)
    (fun h157 => Seeds.six1 (r132 m) (Seeds.swap_last h157) (Seeds.swap_last h125) h0 h79 h31 h26)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)
    (fun h161 => ctx.cL20 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L272 ctx, L97 ctx, L295 ctx, L54 ctx, L167 ctx, L221 ctx, L169 ctx, L284 ctx, t4347 ctx⟩

end SevenDirections.Checked.B54
