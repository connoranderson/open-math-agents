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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 69. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B68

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
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL283 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W121 m → W139 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL40 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W131 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL199 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W142 m → False
  cL259 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W61 m → W120 m → W160 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL598 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W127 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL538 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W79 m → W185 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  ct5383 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W62 m → W122 m → W129 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL380 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W122 m → W129 m → False
  cL501 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W181 m → False
  cL544 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W141 m → W185 m → False
  cL638 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W100 m → W139 m → False
  cL428 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W120 m → W158 m → False
  cL526 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W130 m → W185 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL348 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W80 m → False

theorem t5384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => ctx.ct5383 m h0 h7 h14 h46 h62 h122 h129)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h122 : W122 m) (h129 : W129 m) : False :=
  t5384 ctx m h0 h7 h14 h46 h122 h129

theorem t5385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h130 : W130 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cL172 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h83) (Seeds.swap_last h31) (Seeds.swap_first h46) h0 (Seeds.swap_first h130))
    (fun h67 => ctx.cL500 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h67) (Seeds.swap_last h181) h7)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL214 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_last h130) h181 h0 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h46))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL278 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h46) (Seeds.swap_first h0))

theorem t5386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r1112 m) h139 h126 (Seeds.swap_first h181))
    (fun h127 => ctx.cL20 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_first h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5385 ctx m h0 h7 h14 h31 h46 h83 h130 h181)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL494 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.six52 (r3204 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h29 => ctx.cL283 m h0 h7 h14 h29 h46 h121 h139)

theorem t5388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL182 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h14) h7 (Seeds.swap_last h121) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t5387 ctx m h0 h7 h14 h33 h46 h65 h83 h121 h129 h139 h181)

theorem t5389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r157 m) (Seeds.swap_first h46) (Seeds.swap_first h120) h181 (Seeds.swap_first h83))
    (fun h121 => t5388 ctx m h0 h7 h14 h33 h46 h83 h121 h129 h139 h181)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => ctx.cL431 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h83) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t5390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h83 : W83 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r1112 m) h139 h126 (Seeds.swap_first h181))
    (fun h127 => ctx.cL20 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_first h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5389 ctx m h0 h7 h14 h33 h46 h83 h129 h139 h181)
    (fun h130 => ctx.cL249 m h0 h7 h14 h33 h46 h130 h139)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h83 : W83 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5386 ctx m h0 h7 h14 h31 h46 h83 h139 h181)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5390 ctx m h0 h7 h14 h33 h46 h83 h139 h181)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL47 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h35) (Seeds.swap_last h181) h7)

theorem t5392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit52 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t5391 ctx m h0 h7 h14 h46 h83 h139 h181)

theorem L501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h139 : W139 m) (h181 : W181 m) : False :=
  t5392 ctx m h0 h7 h14 h46 h139 h181

theorem t5393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h125 : W125 m) (h141 : W141 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL6 (r3446 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => ctx.cL259 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h157)) h130 (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h125 : W125 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t5393 ctx m h0 h7 h14 h33 h125 h141 h157 h185)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit100 (r1198 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h96 : W96 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => ctx.cL143 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h122 => Seeds.five3 (r2352 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h14))
    (fun h123 => ctx.cL639 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_first h79) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => t5394 ctx m h0 h7 h14 h33 h46 h79 h125 h141 h185)

theorem t5396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h79 : W79 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t5395 ctx m h0 h7 h14 h33 h46 h79 h96 h141 h185)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h99 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL451 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h100) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h125 : W125 m) (h141 : W141 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL165 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h0) (Seeds.swap_last h61))
    (fun h62 => Seeds.unit60 (r1327 m) h14 (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h63 => ctx.cL52 (r126 m) h7 h0 h63 h35 (Seeds.swap_last (Seeds.swap_first h125)) h157)
    (fun h64 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h96 : W96 m) (h125 : W125 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1274 m) (Seeds.swap_last h46) (Seeds.swap_last h156) (Seeds.swap_last h96))
    (fun h157 => t5397 ctx m h0 h7 h14 h35 h46 h125 h141 h157 h185)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h79 : W79 m) (h96 : W96 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.unit73 (r2188 m) (Seeds.swap_first h96) (Seeds.swap_last h185) (Seeds.swap_first h121) h7 h46 h141)
    (fun h122 => Seeds.five3 (r2352 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h14))
    (fun h123 => ctx.cL639 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_first h79) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => t5398 ctx m h0 h7 h14 h35 h46 h96 h125 h141 h185)

theorem t5400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h99 : W99 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL165 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h0) (Seeds.swap_last h61))
    (fun h62 => Seeds.unit60 (r1327 m) h14 (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h63 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h64 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t5401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h79 : W79 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t5399 ctx m h0 h7 h14 h35 h46 h79 h96 h141 h185)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h99 => t5400 ctx m h0 h7 h14 h46 h99 h141 h185)
    (fun h100 => ctx.cL451 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h100) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h79 : W79 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL704 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5396 ctx m h0 h7 h14 h33 h46 h79 h141 h185)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t5401 ctx m h0 h7 h14 h35 h46 h79 h141 h185)

theorem t5403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5402 ctx m h0 h7 h14 h46 h79 h141 h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h141 : W141 m) (h185 : W185 m) : False :=
  t5403 ctx m h0 h7 h14 h46 h141 h185

theorem t5404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r1754 m) (Seeds.swap_last h180) h82 h100)
    (fun h181 => ctx.cL117 m h0 h7 h14 h33 h47 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)

theorem t5405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h82 : W82 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL251 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_last h31) (Seeds.swap_first h100) h7)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5404 ctx m h0 h7 h14 h33 h47 h82 h100 h139)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t5406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL555 (r3384 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h0))
    (fun h82 => t5405 ctx m h0 h7 h14 h47 h82 h100 h139)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h100 : W100 m) (h139 : W139 m) : False :=
  t5406 ctx m h0 h7 h14 h47 h100 h139

theorem t5407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h79 : W79 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.five36 (r1040 m) h158 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h66) (Seeds.swap_last h81))
    (fun h67 => ctx.cL451 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h47))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.five35 (r3662 m) (Seeds.swap_first h71) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h120))

theorem t5409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL11 (r1742 m) h180 (Seeds.swap_first h120) (Seeds.swap_first h0) (Seeds.swap_first h158))
    (fun h181 => ctx.cL20 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h182 => t5408 ctx m h0 h14 h33 h47 h81 h120 h129 h139 h158 h182)
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => ctx.cL12 (r4106 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h120))

theorem t5410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5409 ctx m h0 h14 h33 h47 h81 h120 h129 h139 h158)
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL11 (r1742 m) h180 (Seeds.swap_first h120) (Seeds.swap_first h0) (Seeds.swap_first h158))
    (fun h181 => ctx.cL20 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h182 => ctx.cL451 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h47))
    (fun h183 => ctx.cL12 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h139))
    (fun h184 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => ctx.cL12 (r4106 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h120))

theorem t5412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.five36 (r1040 m) h158 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h66) (Seeds.swap_last h81))
    (fun h67 => t5411 ctx m h0 h47 h63 h67 h81 h120 h129 h139 h158)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL622 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h69 h35)
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t5413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL210 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5412 ctx m h0 h7 h14 h35 h47 h63 h81 h120 h129 h139 h158)
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h47 : W47 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL197 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h120)) h47)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t5413 ctx m h0 h7 h14 h35 h47 h63 h81 h120 h139 h158)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t5415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL637 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h47) h120)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5410 ctx m h0 h14 h33 h47 h81 h120 h139 h158)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t5414 ctx m h0 h7 h14 h35 h47 h81 h120 h139 h158)

theorem t5416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h81 : W81 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t5415 ctx m h0 h7 h14 h47 h81 h120 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5407 ctx m h0 h7 h14 h79 h120 h158)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5416 ctx m h0 h7 h14 h47 h81 h120 h158)
    (fun h82 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h120 : W120 m) (h158 : W158 m) : False :=
  t5417 ctx m h0 h7 h14 h47 h120 h158

theorem t5418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h69 : W69 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL199 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h99))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL66 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h99 (Seeds.swap_first h61))
    (fun h34 => ctx.cL347 m h0 h7 h34 h99 h130)
    (fun h35 => ctx.cL29 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_first h185) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h99))

theorem t5419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h81 : W81 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit52 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) h66 (Seeds.swap_first h81))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t5418 ctx m h0 h7 h14 h61 h69 h99 h130 h185)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cK54 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t5420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h45 : W45 m) (h61 : W61 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit74 (r4305 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h0))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL66 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h99 (Seeds.swap_first h61))
    (fun h34 => ctx.cL347 m h0 h7 h34 h99 h130)
    (fun h35 => ctx.cL14 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h35) (Seeds.swap_last h45) (Seeds.swap_last h99))

theorem t5421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h82 : W82 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => ctx.cL538 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h99) h14 (Seeds.swap_first h130))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5420 ctx m h0 h7 h14 h45 h61 h99 h130)
    (fun h46 => ctx.cL8 (r168 m) (Seeds.swap_last h7) h61 h82 h46)
    (fun h47 => ctx.cL637 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h99)) h0)

theorem t5422 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit107 (r711 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h156)) h61 (Seeds.swap_last h14) (Seeds.swap_first h28))
    (fun h157 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h158 => Seeds.six72 (r504 m) (Seeds.swap_first h158) (Seeds.swap_last h14) (Seeds.swap_last h66) h0 (Seeds.swap_first h130) (Seeds.swap_first h82) h7)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit72 (r4222 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h0) (Seeds.swap_first h28) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => t5421 ctx m h0 h7 h14 h26 h61 h82 h99 h130)
    (fun h27 => ctx.cL539 (r272 m) h61 h66 (Seeds.swap_last h0) h99 (Seeds.swap_first h27) (Seeds.swap_last h14))
    (fun h28 => t5422 ctx m h0 h7 h14 h28 h61 h66 h82 h99 h130 h185)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t5424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL431 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_last h31) h0)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL66 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h99 (Seeds.swap_first h61))
    (fun h34 => ctx.cL347 m h0 h7 h34 h99 h130)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t5425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h82 : W82 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t5423 ctx m h0 h7 h14 h61 h66 h82 h99 h130 h185)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit52 (r3314 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t5424 ctx m h0 h7 h14 h61 h71 h82 h99 h130 h185)

theorem t5426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL431 (r170 m) (Seeds.swap_last h7) h79 h61 h0 (Seeds.swap_first h99) h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5419 ctx m h0 h7 h14 h61 h81 h99 h130 h185)
    (fun h82 => t5425 ctx m h0 h7 h14 h61 h82 h99 h130 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t5427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5426 ctx m h0 h7 h14 h61 h99 h130 h185)
    (fun h62 => ctx.cL365 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h99) h130)
    (fun h63 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h64 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h99 : W99 m) (h130 : W130 m) (h185 : W185 m) : False :=
  t5427 ctx m h0 h7 h14 h99 h130 h185

theorem t5428 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.six12 (r288 m) (Seeds.swap_first h156) h82 (Seeds.swap_last h25) (Seeds.swap_last h0) h14 (Seeds.swap_first h141) (Seeds.swap_last h62))
    (fun h83 => Seeds.five37 (r852 m) (Seeds.swap_first h0) h122 (Seeds.swap_last (Seeds.swap_first h35)) h25 (Seeds.swap_last (Seeds.swap_first h83)))

theorem t5429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.six15 (r414 m) h34 (Seeds.swap_first h141) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h14) (Seeds.swap_first h156))
    (fun h35 => t5428 ctx m h0 h7 h14 h25 h35 h62 h122 h141 h156)

theorem t5430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h82 : W82 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL431 m h0 h7 h14 h31 h82 h141)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h35 => Seeds.five35 (r3632 m) (Seeds.swap_first h82) (Seeds.swap_first h35) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h122))

theorem t5431 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five36 (r3144 m) (Seeds.swap_first h122) (Seeds.swap_last h83) h156 (Seeds.swap_last h14) h31)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t5432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => t5430 ctx m h0 h7 h14 h29 h62 h82 h122 h141 h156)
    (fun h83 => t5431 ctx m h0 h14 h29 h62 h83 h122 h156)

theorem t5433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t5429 ctx m h0 h7 h14 h25 h62 h122 h141 h156)
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t5432 ctx m h0 h7 h14 h29 h62 h122 h141 h156)

theorem t5434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t5433 ctx m h0 h7 h14 h62 h122 h141 h156)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  t5434 ctx m h0 h7 h14 h122 h141 h156

theorem t5435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL136 (r24 m) (Seeds.swap_last h0) h25 h7 h43 h65 h156)
    (fun h157 => ctx.cL80 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h66) h157 (Seeds.swap_first h43))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit6 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r374 m) h43 (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.six58 (r2526 m) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h161) (Seeds.swap_first h15) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h25)) h66 h182)

theorem t5436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL157 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h123) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t5435 ctx m h0 h7 h15 h25 h34 h43 h65 h66 h123 h131 h182)

theorem t5437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.five35 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h181) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) h25)
    (fun h182 => t5436 ctx m h0 h7 h15 h25 h34 h43 h65 h66 h80 h123 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL195 (r518 m) h80 (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_first h184) (Seeds.swap_last h123))
    (fun h185 => ctx.cL140 (r24 m) (Seeds.swap_last h0) h25 h43 (Seeds.swap_first h123) (Seeds.swap_last h185))

theorem t5438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t5437 ctx m h0 h7 h15 h25 h34 h43 h65 h66 h80 h123)
    (fun h81 => ctx.cL20 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h15)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL342 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_first h65) (Seeds.swap_last h66))

theorem t5439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => t5438 ctx m h0 h7 h15 h25 h34 h43 h65 h66 h123)
    (fun h67 => ctx.cL448 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h34) (Seeds.swap_last h43))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL195 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h43))
    (fun h71 => ctx.cL598 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 (Seeds.swap_last (Seeds.swap_first h71)) h34)

theorem t5440 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h98 : W98 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five36 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h15) (Seeds.swap_last h184) (Seeds.swap_first h127))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.five35 (r2532 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h184) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) h15)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t5441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.five35 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h181) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) h25)
    (fun h182 => Seeds.five0 (r120 m) h25 h98 h123 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t5440 ctx m h0 h7 h15 h25 h35 h98 h184)
    (fun h185 => ctx.cL140 (r24 m) (Seeds.swap_last h0) h25 h43 (Seeds.swap_first h123) (Seeds.swap_last h185))

theorem t5442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h140 => ctx.cL573 (r126 m) h7 h25 h140 h184)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.six52 (r2166 m) h43 (Seeds.swap_last h101) (Seeds.swap_last h184) h143 (Seeds.swap_first h25) h35 h65)

theorem t5443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h81 => ctx.cL20 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h15)
    (fun h82 => t5442 ctx m h0 h7 h15 h25 h35 h43 h65 h82 h101 h184)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t5444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h101 : W101 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.five35 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h181) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) h25)
    (fun h182 => Seeds.five7 (r1856 m) (Seeds.swap_last h123) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h101) (Seeds.swap_first h43))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t5443 ctx m h0 h7 h15 h25 h35 h43 h65 h101 h184)
    (fun h185 => ctx.cL140 (r24 m) (Seeds.swap_last h0) h25 h43 (Seeds.swap_first h123) (Seeds.swap_last h185))

theorem t5445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t5441 ctx m h0 h7 h15 h25 h35 h43 h65 h98 h123)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t5444 ctx m h0 h7 h15 h25 h35 h43 h65 h101 h123)

theorem t5446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL87 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_last h32) h65 h43 h15)
    (fun h33 => ctx.cL210 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h43 h25 h33)
    (fun h34 => t5439 ctx m h0 h7 h15 h25 h34 h43 h65 h123)
    (fun h35 => t5445 ctx m h0 h7 h15 h25 h35 h43 h65 h123)

theorem t5447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => ctx.cL12 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h120)) h25)
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => t5446 ctx m h0 h7 h15 h25 h43 h65 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) : False :=
  t5447 ctx m h0 h7 h15 h25 h43 h65

theorem t5448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h61 : W61 m) (h99 : W99 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))

theorem t5449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h63 : W63 m) (h99 : W99 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => ctx.cL236 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h182 => ctx.cL659 (r3438 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h15))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t5450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h63 : W63 m) (h99 : W99 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit60 (r659 m) h99 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => t5449 ctx m h0 h7 h15 h26 h32 h63 h99 h131 h139 h161)

theorem t5451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h63 : W63 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t5450 ctx m h0 h7 h15 h26 h32 h63 h99 h139 h161)
    (fun h140 => Seeds.unit100 (r1073 m) h161 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h140) (Seeds.swap_last h15) (Seeds.swap_last h99))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5448 ctx m h0 h7 h15 h26 h61 h99)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t5451 ctx m h0 h7 h15 h26 h32 h63 h99 h161)
    (fun h64 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t5453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit60 (r659 m) h99 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => ctx.cL40 m h0 h7 h15 h26 h32 h46 h131)

theorem t5454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t5453 ctx m h0 h7 h15 h26 h32 h46 h99 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t5452 ctx m h0 h7 h15 h26 h32 h42 h99 h161)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL505 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_first h99) (Seeds.swap_last h0) h15)
    (fun h46 => t5454 ctx m h0 h7 h15 h26 h32 h46 h99)
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h156) (Seeds.swap_last h32))
    (fun h157 => ctx.cL6 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32) (Seeds.swap_last h15))
    (fun h158 => ctx.cL3 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t5455 ctx m h0 h7 h15 h26 h32 h99 h161)

theorem L319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h99 : W99 m) : False :=
  t5456 ctx m h0 h7 h15 h26 h32 h99

theorem t5457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2592 m) (Seeds.swap_last h99) (Seeds.swap_first h156) h42)
    (fun h157 => Seeds.six11 (r3062 m) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h42))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL391 (r62 m) h42 h26 h7 h15 (Seeds.swap_last h80) (Seeds.swap_first h159))
    (fun h160 => Seeds.unit107 (r2872 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last h0))
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t5458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL687 (r368 m) h26 h42 (Seeds.swap_last h7) h96 (Seeds.swap_last h80) h143)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t5457 ctx m h0 h7 h15 h26 h34 h42 h63 h80 h99)
    (fun h100 => ctx.cL68 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last h143) h42 (Seeds.swap_first h100))
    (fun h101 => ctx.cL20 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 h34)

theorem t5459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL547 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h80) h34)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t5458 ctx m h0 h7 h15 h26 h34 h42 h63 h80 h143)
    (fun h64 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h65 => ctx.cL87 (r62 m) h42 h26 h7 h34 (Seeds.swap_last h80) (Seeds.swap_first h65))

theorem t5460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t5459 ctx m h0 h7 h15 h26 h34 h42 h80 h143)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL329 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 h45)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t5461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h80 : W80 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL70 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last h139) h26 (Seeds.swap_first h80))
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => t5460 ctx m h0 h7 h15 h26 h34 h80 h143)

theorem L348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h80 : W80 m) : False :=
  t5461 ctx m h0 h7 h15 h26 h34 h80

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L380 ctx, L501 ctx, L544 ctx, L638 ctx, L428 ctx, L526 ctx, L499 ctx, L565 ctx, L319 ctx, L348 ctx⟩

end SevenDirections.Checked.B68
