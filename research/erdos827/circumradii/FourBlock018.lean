import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
import FourLabels07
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

/-! Conditional deductions for the seven-point chord proof, block 19. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B18

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  ct1461 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W79 m → W138 m → W181 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False

theorem t1462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h130 : W130 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL11 (r1976 m) (Seeds.swap_last h130) (Seeds.swap_last h181) (Seeds.swap_first h79) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit92 (r2102 m) (Seeds.swap_last h130) (Seeds.swap_first h33) h159 (Seeds.swap_last h14) (Seeds.swap_first h0) h181)
    (fun h160 => ctx.cL276 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h160) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL247 (r920 m) (Seeds.swap_last h126) h140 (Seeds.swap_first h7) (Seeds.swap_last h181) (Seeds.swap_first h79))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six8 (r2726 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => t1462 ctx m h0 h7 h14 h33 h47 h79 h130 h140 h181)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.ct1461 m h0 h7 h14 h33 h47 h79 h138 h181)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t1463 ctx m h0 h7 h14 h33 h47 h79 h140 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1465 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h126 : W126 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h158 => Seeds.unit74 (r2820 m) (Seeds.swap_first h126) h158 h181 h47)
    (fun h159 => Seeds.five2 (r2330 m) h159 (Seeds.swap_first h33) h126 (Seeds.swap_first h181))
    (fun h160 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h67 : W67 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL14 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h67 : W67 m) (h82 : W82 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h158 => t1466 ctx m h0 h14 h26 h33 h47 h67 h158)
    (fun h159 => Seeds.unit6 (r1856 m) h181 h129 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h67 => t1467 ctx m h0 h7 h14 h26 h33 h47 h67 h82 h129 h181)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL165 (r2478 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)) h82 (Seeds.swap_last (Seeds.swap_first h47)))

theorem t1469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t1468 ctx m h0 h7 h14 h26 h33 h47 h82 h129 h181)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.six73 (r3296 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h181) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82))
    (fun h29 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t1470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => t1465 ctx m h0 h7 h33 h47 h82 h126 h181)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1469 ctx m h0 h7 h14 h33 h47 h82 h129 h181)
    (fun h130 => Seeds.six5 (r3684 m) (Seeds.swap_last h7) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h82) (Seeds.swap_first h47))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1464 ctx m h0 h7 h14 h33 h47 h79 h181)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => t1470 ctx m h0 h7 h14 h33 h47 h82 h181)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L117 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h181 : W181 m) : False :=
  t1471 ctx m h0 h7 h14 h33 h47 h181

theorem t1472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit52 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) h182 h140)
    (fun h141 => Seeds.six5 (r198 m) (Seeds.swap_last h141) h7 (Seeds.swap_first h101) (Seeds.swap_last h26) h79 (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => t1472 ctx m h0 h7 h14 h26 h42 h79 h101 h121 h129 h182)
    (fun h183 => Seeds.five13 (r3612 m) (Seeds.swap_first h14) (Seeds.swap_first h101) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h183)) h63)
    (fun h184 => Seeds.five35 (r1560 m) (Seeds.swap_first h7) h129 h79 h184 h101)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL49 (r368 m) h26 h42 (Seeds.swap_last h7) h101 h14 (Seeds.swap_first h157))
    (fun h158 => Seeds.unit72 (r2121 m) h121 (Seeds.swap_last h101) (Seeds.swap_last h158) (Seeds.swap_last h81) h129)
    (fun h159 => Seeds.five36 (r3432 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h66) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1473 ctx m h0 h7 h14 h26 h42 h63 h66 h79 h101 h121 h129)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1474 ctx m h0 h7 h14 h26 h33 h42 h66 h81 h101 h121 h129)
    (fun h82 => ctx.cL14 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1476 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.six30 (r3360 m) (Seeds.swap_last h129) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h121) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => ctx.cL20 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h140) (Seeds.swap_first h121))
    (fun h141 => Seeds.six5 (r198 m) (Seeds.swap_last h141) h7 (Seeds.swap_first h101) (Seeds.swap_last h26) h79 (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1476 ctx m h7 h14 h26 h42 h65 h79 h101 h121 h129 h159 h182)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five36 (r3432 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h66) (Seeds.swap_last h0))
    (fun h82 => L117 ctx (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) h101 h42 (Seeds.swap_last h82) (Seeds.swap_first h129))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL49 (r368 m) h26 h42 (Seeds.swap_last h7) h101 h14 (Seeds.swap_first h157))
    (fun h158 => ctx.cL14 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h121)) h182 h158)
    (fun h159 => t1477 ctx m h0 h7 h14 h26 h42 h65 h66 h101 h121 h129 h159 h182)
    (fun h160 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => t1478 ctx m h0 h7 h14 h26 h33 h42 h65 h66 h101 h121 h129 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.six73 (r1586 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h42)) h129 h33 (Seeds.swap_last h65) h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1475 ctx m h0 h7 h14 h26 h33 h42 h63 h66 h101 h121 h129)
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => t1479 ctx m h0 h7 h14 h26 h33 h42 h65 h66 h101 h121 h129)

theorem t1481 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit59 (r1192 m) h66 (Seeds.swap_last h139) (Seeds.swap_first h129) (Seeds.swap_first h42) (Seeds.swap_first h125))
    (fun h140 => ctx.cL70 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h33) (Seeds.swap_first h125) (Seeds.swap_first h101))
    (fun h141 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch20 m
    (fun h120 => Seeds.six52 (r1760 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h129) (Seeds.swap_first h66) (Seeds.swap_first h120))
    (fun h121 => t1480 ctx m h0 h7 h14 h26 h33 h42 h66 h101 h121 h129)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1481 ctx m h7 h14 h33 h42 h66 h101 h125 h129)

theorem t1483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h121 => ctx.cL276 (r1982 m) h182 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six74 (r566 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h26) (Seeds.swap_last h79) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h0))

theorem t1484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t1483 ctx m h0 h7 h26 h46 h66 h79 h129 h138 h157 h182)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL14 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h138) (Seeds.swap_first h159) h129)
    (fun h160 => Seeds.five35 (r126 m) h0 h79 h33 h101 h160)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => t1484 ctx m h0 h7 h26 h33 h46 h66 h79 h101 h129 h138 h182)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.six5 (r198 m) (Seeds.swap_last h141) h7 (Seeds.swap_first h101) (Seeds.swap_last h26) h79 (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => t1485 ctx m h0 h7 h14 h26 h33 h46 h66 h79 h101 h129 h182)
    (fun h183 => Seeds.five2 (r1682 m) (Seeds.swap_first h66) h129 h183 h79)
    (fun h184 => Seeds.five35 (r1560 m) (Seeds.swap_first h7) h129 h79 h184 h101)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1487 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h121 => Seeds.five32 (r864 m) h121 h129 h46 h81 (Seeds.swap_last h101))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six75 (r1874 m) h0 (Seeds.swap_first h138) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t1488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => t1487 ctx m h0 h7 h26 h33 h46 h66 h81 h101 h129 h138 h182)
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => Seeds.unit80 (r2926 m) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h63) (Seeds.swap_first h26))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL165 (r272 m) h61 h66 h101 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h138))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1488 ctx m h0 h7 h14 h26 h33 h46 h63 h66 h81 h101 h129 h138 h157)
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => L117 ctx (r1274 m) (Seeds.swap_last h46) (Seeds.swap_last h157) (Seeds.swap_last h138) (Seeds.swap_first h14) (Seeds.swap_first h129) (Seeds.swap_first h65))

theorem t1490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => t1489 ctx m h0 h7 h14 h26 h33 h46 h66 h81 h101 h129 h138 h157)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t1490 ctx m h0 h7 h14 h26 h33 h46 h66 h81 h101 h129 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h160 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1486 ctx m h0 h7 h14 h26 h33 h46 h66 h79 h101 h129)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1491 ctx m h0 h7 h14 h26 h33 h46 h66 h81 h101 h129)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => t1482 ctx m h0 h7 h14 h26 h33 h42 h66 h101 h129)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66))
    (fun h46 => t1492 ctx m h0 h7 h14 h26 h33 h46 h66 h101 h129)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h129 : W129 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1142 m) h157 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h121 => Seeds.six8 (r152 m) (Seeds.swap_first h157) (Seeds.swap_last h14) h182 (Seeds.swap_first h121) (Seeds.swap_last h129) h79)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => ctx.cL165 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) h33 (Seeds.swap_first h182) h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t1494 ctx m h0 h14 h29 h33 h66 h79 h129 h157 h182)
    (fun h158 => ctx.cL24 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.five35 (r126 m) h0 h79 h33 h101 h160)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => t1495 ctx m h0 h14 h29 h33 h66 h79 h101 h129 h182)
    (fun h183 => Seeds.five2 (r1682 m) (Seeds.swap_first h66) h129 h183 h79)
    (fun h184 => Seeds.five35 (r1560 m) (Seeds.swap_first h7) h129 h79 h184 h101)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => Seeds.unit100 (r2273 m) (Seeds.swap_last h101) (Seeds.swap_last h7) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h43))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.six74 (r2688 m) (Seeds.swap_last h42) (Seeds.swap_first h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h81) h29)
    (fun h43 => t1497 ctx m h0 h7 h33 h43 h66 h81 h101 h129)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit100 (r2746 m) h157 (Seeds.swap_first h14) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t1498 ctx m h0 h7 h14 h29 h33 h63 h66 h81 h101 h129 h140)
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL286 m h0 h7 h14 h29 h138 h157)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => t1499 ctx m h0 h7 h14 h29 h33 h66 h81 h101 h129 h140 h157)
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t1500 ctx m h0 h7 h14 h29 h33 h66 h81 h101 h129 h157)
    (fun h158 => Seeds.unit59 (r230 m) (Seeds.swap_last h158) h66 h101 h0 h81)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.six60 (r3240 m) (Seeds.swap_last h82) (Seeds.swap_last h7) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h33) (Seeds.swap_last h101) h138)
    (fun h139 => ctx.cL8 (r1758 m) (Seeds.swap_last h129) (Seeds.swap_first h66) h183 h139)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit61 (r2796 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h61)) h183 (Seeds.swap_last h82) h7)
    (fun h62 => t1502 ctx m h0 h7 h14 h29 h33 h62 h66 h82 h101 h129 h183)
    (fun h63 => Seeds.five2 (r3318 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.six60 (r3240 m) (Seeds.swap_last h82) (Seeds.swap_last h7) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h33) (Seeds.swap_last h101) h138)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h129 : W129 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit52 (r272 m) h61 h66 h82 h184)
    (fun h62 => t1504 ctx m h0 h7 h14 h29 h33 h62 h66 h82 h101 h129)
    (fun h63 => Seeds.five2 (r3318 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => t1503 ctx m h0 h7 h14 h29 h33 h66 h82 h101 h129 h183)
    (fun h184 => t1505 ctx m h0 h7 h14 h29 h33 h66 h82 h101 h129 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1496 ctx m h0 h7 h14 h29 h33 h66 h79 h101 h129)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1501 ctx m h0 h7 h14 h29 h33 h66 h81 h101 h129)
    (fun h82 => t1506 ctx m h0 h7 h14 h29 h33 h66 h82 h101 h129)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t1493 ctx m h0 h7 h14 h26 h33 h66 h101 h129)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => t1507 ctx m h0 h7 h14 h29 h33 h66 h101 h129)

theorem t1509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.six70 (r1838 m) (Seeds.swap_last (Seeds.swap_first h7)) h141 (Seeds.swap_first h26) (Seeds.swap_last h101) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h66)) h130)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.five37 (r2594 m) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h121)) h66 (Seeds.swap_last (Seeds.swap_first h130)) h42)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.unit60 (r675 m) h101 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h125 => t1509 ctx m h0 h7 h33 h63 h66 h79 h101 h125 h130 h141)

theorem t1511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL165 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_first h61) (Seeds.swap_last h79))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t1510 ctx m h0 h7 h33 h42 h63 h66 h79 h101 h130 h141 h184)
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit80 (r166 m) (Seeds.swap_first h33) (Seeds.swap_first h101) (Seeds.swap_last h130) (Seeds.swap_last h42) h65 h7)

theorem t1512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h141 => t1511 ctx m h0 h7 h33 h42 h66 h79 h101 h130 h141 h184)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL165 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_first h61) (Seeds.swap_last h79))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit66 (r129 m) h101 h130 h123 (Seeds.swap_first h65))

theorem t1514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => ctx.cL243 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) (Seeds.swap_first h0) (Seeds.swap_first h26))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t1513 ctx m h0 h7 h33 h66 h79 h101 h123 h130)
    (fun h124 => Seeds.unit60 (r675 m) h101 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h125 => t1514 ctx m h0 h7 h33 h66 h101 h125 h130 h138 h184)

theorem t1516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL165 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_first h61) (Seeds.swap_last h79))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.five37 (r38 m) h25 h7 (Seeds.swap_first h101) h65 (Seeds.swap_first h130))

theorem t1517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t1516 ctx m h0 h7 h25 h33 h66 h79 h101 h130)
    (fun h26 => Seeds.six70 (r1838 m) (Seeds.swap_last (Seeds.swap_first h7)) h141 (Seeds.swap_first h26) (Seeds.swap_last h101) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h66)) h130)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => ctx.cL243 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h130) (Seeds.swap_last h66))

theorem t1518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t1517 ctx m h0 h7 h33 h46 h66 h79 h101 h130 h141 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL11 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_first h79) (Seeds.swap_last h159))
    (fun h160 => Seeds.five35 (r126 m) h0 h79 h33 h101 h160)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t1515 ctx m h0 h7 h33 h46 h66 h79 h101 h130 h138 h184)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t1518 ctx m h0 h7 h33 h46 h66 h79 h101 h130 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t1512 ctx m h0 h7 h14 h33 h42 h66 h79 h101 h130 h184)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66))
    (fun h46 => t1519 ctx m h0 h7 h14 h33 h46 h66 h79 h101 h130 h184)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => ctx.cL165 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h0))
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL14 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h66)) h183 h79)
    (fun h184 => t1520 ctx m h0 h7 h14 h33 h66 h79 h101 h130 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1522 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit100 (r3472 m) h180 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t1523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h43 => Seeds.six72 (r3134 m) (Seeds.swap_last h130) (Seeds.swap_first h81) (Seeds.swap_first h62) h101 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66))
    (fun h46 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h62 : W62 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r617 m) h33 h138 (Seeds.swap_first h180))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => t1523 ctx m h0 h7 h14 h33 h62 h66 h81 h101 h130 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h62 => t1524 ctx m h0 h7 h14 h33 h62 h66 h81 h101 h130 h180)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => t1522 ctx m h7 h14 h26 h33 h66 h101 h130 h180)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => t1525 ctx m h0 h7 h14 h29 h33 h66 h81 h101 h130 h180)

theorem t1527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.five37 (r38 m) h25 h7 (Seeds.swap_first h101) h65 (Seeds.swap_first h130))

theorem t1528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t1527 ctx m h0 h7 h14 h25 h33 h66 h101 h130 h157 h184)
    (fun h26 => ctx.cL243 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) (Seeds.swap_first h0) (Seeds.swap_first h26))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => ctx.cL286 m h0 h7 h14 h29 h138 h157)

theorem t1529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h140 : W140 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cK54 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_first h184) (Seeds.swap_last h157) (Seeds.swap_first h120))
    (fun h121 => Seeds.unit72 (r3536 m) (Seeds.swap_last h121) (Seeds.swap_first h66) (Seeds.swap_first h0) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cK55 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_first h184) (Seeds.swap_last h157) h123)
    (fun h124 => Seeds.unit60 (r675 m) h101 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h125 => Seeds.unit52 (r1280 m) (Seeds.swap_last h140) (Seeds.swap_last h157) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h184)))

theorem t1530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h140 : W140 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL231 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_first h81) (Seeds.swap_last h25) (Seeds.swap_last h7) h33)
    (fun h26 => Seeds.five40 (r1250 m) (Seeds.swap_last h157) (Seeds.swap_first h130) (Seeds.swap_last h140) h26 (Seeds.swap_last h66))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => t1529 ctx m h0 h29 h66 h81 h101 h130 h140 h157 h184)

theorem t1531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h140 : W140 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h43 => t1530 ctx m h0 h7 h33 h43 h66 h81 h101 h130 h140 h157 h184)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t1528 ctx m h0 h7 h14 h33 h66 h101 h130 h138 h157 h184)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => t1531 ctx m h0 h7 h14 h33 h66 h81 h101 h130 h140 h157 h184)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t1532 ctx m h0 h7 h14 h33 h66 h81 h101 h130 h157 h184)
    (fun h158 => Seeds.unit59 (r230 m) (Seeds.swap_last h158) h66 h101 h0 h81)
    (fun h159 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => t1526 ctx m h0 h7 h14 h33 h66 h81 h101 h130 h180)
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => t1533 ctx m h0 h7 h14 h33 h66 h81 h101 h130 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1535 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => Seeds.six7 m h101 h130 h82 h14 h66 h7 h62)
    (fun h63 => ctx.cL20 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => ctx.cL16 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101) (Seeds.swap_first h33))
    (fun h65 => Seeds.unit80 (r166 m) (Seeds.swap_first h33) (Seeds.swap_first h101) (Seeds.swap_last h130) (Seeds.swap_last h42) h65 h7)

theorem t1536 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t1535 ctx m h7 h14 h33 h42 h66 h82 h101 h130 h184)
    (fun h43 => ctx.cL10 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 (Seeds.swap_last (Seeds.swap_first h130)) h43 h7)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h66))
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1537 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r78 m) h14 h26 (Seeds.swap_first h82) h159 (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t1536 ctx m h7 h14 h33 h66 h82 h101 h130 h159 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five7 (r1802 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last h25) h101 (Seeds.swap_first h159))
    (fun h26 => t1537 ctx m h7 h14 h26 h33 h66 h82 h101 h130 h159)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.five36 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h82))
    (fun h158 => Seeds.six72 (r504 m) (Seeds.swap_first h158) (Seeds.swap_last h14) (Seeds.swap_last h66) h0 (Seeds.swap_first h130) (Seeds.swap_first h82) h7)
    (fun h159 => t1538 ctx m h0 h7 h14 h33 h66 h82 h101 h130 h159)
    (fun h160 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t1540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1521 ctx m h0 h7 h14 h33 h66 h79 h101 h130)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1534 ctx m h0 h7 h14 h33 h66 h81 h101 h130)
    (fun h82 => t1539 ctx m h0 h7 h14 h33 h66 h82 h101 h130)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r1032 m) (Seeds.swap_last h33) h126 h66)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1508 ctx m h0 h7 h14 h33 h66 h101 h129)
    (fun h130 => t1540 ctx m h0 h7 h14 h33 h66 h101 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) : False :=
  t1541 ctx m h0 h7 h14 h33 h66 h101

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L117 ctx, L242 ctx⟩

end SevenDirections.Checked.B18
