import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
import FourLabels08
import FourLabels09
import FourLabels10
import FourLabels11
import FourLabels12
import FourLabels13
import FourLabels15
import FourLabels16
import FourLabels17
import FourLabels18
import FourLabels19
import FourLabels20
import FourLabels21
import FourLabels22
import FourLabels23
import FourLabels25
import FourLabels26
import FourLabels27
import FourLabels28
import FourLabels30
import FourLabels31
import FourLabels32
import FourLabels33
import FourLabels34
import FourLabels36
import FourLabels37
import FourLabels40
import FourLabels41
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 66. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B65

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL102 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W83 m → W126 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL125 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W142 m → W157 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL101 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W81 m → W127 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL170 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W71 m → W126 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL155 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W130 m → False
  cL171 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → W161 m → False
  cL106 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W130 m → W141 m → False
  cL174 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W66 m → W139 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL381 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W68 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  ct5146 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → W121 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL406 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W100 m → W125 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL386 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W120 m → False
  cL379 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W126 m → False
  cL325 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W159 m → False
  cL686 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W120 m → False
  ct5226 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W62 m → W81 m → W122 m → False

theorem t5147 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => ctx.cL165 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h31) (Seeds.swap_last h14))
    (fun h121 => ctx.ct5146 m h0 h7 h14 h26 h31 h65 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h65 : W65 m) : False :=
  t5147 ctx m h0 h7 h14 h26 h31 h65

theorem t5148 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h120 : W120 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.five32 (r198 m) (Seeds.swap_last h14) h82 (Seeds.swap_last h26) (Seeds.swap_first h120) (Seeds.swap_last h157))
    (fun h83 => ctx.cL209 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h7) h83 (Seeds.swap_last h120) (Seeds.swap_first h157))

theorem t5149 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h120 : W120 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h141 => t5148 ctx m h0 h7 h14 h26 h65 h120 h141 h157)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5150 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h100 : W100 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => ctx.cL106 m h0 h7 h14 h26 h33 h42 h130 h141)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL261 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) (Seeds.swap_first h141) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h65))
    (fun h47 => ctx.cL155 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 (Seeds.swap_last (Seeds.swap_first h47)) h130 h65)

theorem t5151 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => L439 ctx m h0 h7 h14 h26 h31 h65)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5150 ctx m h0 h7 h14 h26 h33 h65 h100 h130 h141 h157)
    (fun h34 => ctx.cL177 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 h130 (Seeds.swap_first h26) h34)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t5152 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL155 (r1142 m) h157 (Seeds.swap_last h121) (Seeds.swap_first h26) (Seeds.swap_first h141) (Seeds.swap_first h7) (Seeds.swap_first h130) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL143 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h157) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t5151 ctx m h0 h7 h14 h26 h65 h100 h121 h130 h141 h157)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5153 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r3472 m) h180 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five37 (r2424 m) (Seeds.swap_first h121) h184 (Seeds.swap_last h26) h157 (Seeds.swap_last h14))
    (fun h185 => t5152 ctx m h0 h7 h14 h26 h65 h121 h130 h141 h157 h185)

theorem t5154 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h127 => ctx.cL216 m h0 h7 h26 h65 h127 h157)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit52 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_first h121) h157 h141)
    (fun h130 => t5153 ctx m h0 h7 h14 h26 h65 h121 h130 h141 h157)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5155 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h141 => t5154 ctx m h0 h7 h14 h26 h65 h121 h141 h157)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5156 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => t5149 ctx m h0 h7 h14 h26 h65 h120 h157)
    (fun h121 => t5155 ctx m h0 h7 h14 h26 h65 h121 h157)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h157 : W157 m) : False :=
  t5156 ctx m h0 h7 h14 h26 h65 h157

theorem t5157 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL49 (r368 m) h26 h42 (Seeds.swap_last h7) h101 h14 (Seeds.swap_first h157))
    (fun h158 => ctx.cL329 (r1760 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h125) (Seeds.swap_first h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL244 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h26)) h125 h7)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t5158 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h101 : W101 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL80 (r1982 m) h182 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5157 ctx m h7 h14 h26 h33 h42 h101 h125 h129 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5159 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t5158 ctx m h0 h7 h14 h26 h33 h42 h67 h101 h125 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL36 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) h81 h45)
    (fun h46 => ctx.cL659 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h67) (Seeds.swap_first h125))
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5160 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t5159 ctx m h0 h7 h14 h26 h33 h67 h81 h101 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL73 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h125)) h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL158 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h99 => ctx.cL20 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h99 h81)
    (fun h100 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t5160 ctx m h0 h7 h14 h26 h33 h63 h67 h81 h101 h125)

theorem t5162 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5161 ctx m h0 h7 h14 h26 h33 h63 h67 h81 h125)
    (fun h82 => ctx.cL231 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h82 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h83 => ctx.cL448 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) (Seeds.swap_first h83) h33 h26)

theorem t5163 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit52 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h63) (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL73 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h125)) h184)
    (fun h185 => ctx.cL150 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h98 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h125))

theorem t5164 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h67 : W67 m) (h101 : W101 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL80 (r1982 m) h182 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5165 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t5164 ctx m h0 h7 h14 h26 h35 h67 h101 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL73 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h125)) h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5166 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t5163 ctx m h0 h7 h26 h63 h67 h81 h98 h125)
    (fun h99 => ctx.cL20 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h99 h81)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t5165 ctx m h0 h7 h14 h26 h35 h63 h67 h81 h101 h125)

theorem t5167 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => ctx.cL216 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h99) (Seeds.swap_last h26) (Seeds.swap_first h14) (Seeds.swap_first h83))
    (fun h157 => ctx.cL52 (r126 m) h7 h0 h63 h35 (Seeds.swap_last (Seeds.swap_first h125)) h157)
    (fun h158 => ctx.cL408 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h26) (Seeds.swap_first h158) (Seeds.swap_first h83))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t5168 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL312 m h0 h7 h26 h83 h98 h125)
    (fun h99 => t5167 ctx m h0 h7 h14 h26 h35 h63 h67 h83 h99 h125)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5169 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5166 ctx m h0 h7 h14 h26 h35 h63 h67 h81 h125)
    (fun h82 => ctx.cL231 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h82 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h83 => t5168 ctx m h0 h7 h14 h26 h35 h63 h67 h83 h125)

theorem t5170 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5162 ctx m h0 h7 h14 h26 h33 h63 h67 h125)
    (fun h34 => ctx.cL333 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h34) (Seeds.swap_first h67))
    (fun h35 => t5169 ctx m h0 h7 h14 h26 h35 h63 h67 h125)

theorem t5171 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h67 : W67 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t5170 ctx m h0 h7 h14 h26 h63 h67 h125)
    (fun h64 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h67 : W67 m) (h125 : W125 m) : False :=
  t5171 ctx m h0 h7 h14 h26 h67 h125

theorem t5172 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => L439 ctx (r62 m) h42 h26 h7 h31 h14 (Seeds.swap_first h100))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL408 m h0 h7 h45 h100 h125)
    (fun h46 => ctx.cL74 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h100) h7 h26)
    (fun h47 => ctx.cL682 m h0 h7 h14 h26 h31 h47)

theorem t5173 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r4198 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h181 => Seeds.five22 (r3630 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h181) (Seeds.swap_first h158) (Seeds.swap_last h26))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.six74 (r294 m) (Seeds.swap_first h126) (Seeds.swap_first h141) h79 (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h185) (Seeds.swap_last h14))

theorem t5174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t5173 ctx m h0 h14 h26 h70 h79 h100 h125 h126 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t5174 ctx m h0 h7 h14 h26 h70 h79 h100 h125 h126 h158)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r4220 m) (Seeds.swap_first h70) (Seeds.swap_last h129) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h130 => ctx.cL165 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_first h61) (Seeds.swap_last h79))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5176 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => L439 ctx (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h79 h0 h61 (Seeds.swap_first h33))
    (fun h67 => L673 ctx m h0 h7 h14 h26 h67 h125)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => t5175 ctx m h0 h7 h14 h26 h33 h61 h70 h79 h100 h125 h158)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t5177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5176 ctx m h0 h7 h14 h26 h33 h61 h79 h100 h125 h158)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL103 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 h61 h81)
    (fun h82 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => ctx.cL171 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 h125 h61 (Seeds.swap_first h83))

theorem t5178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5177 ctx m h0 h7 h14 h26 h33 h61 h100 h125 h158)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL246 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h26)) h158 (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h64 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5179 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL101 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h157 h125 h7 h100)
    (fun h158 => t5178 ctx m h0 h7 h14 h26 h33 h100 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t5180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5172 ctx m h0 h7 h14 h26 h31 h100 h125)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5179 ctx m h0 h7 h14 h26 h33 h100 h125)
    (fun h34 => ctx.cL404 m h0 h7 h34 h100 h125)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t5180 ctx m h0 h7 h14 h26 h100 h125

theorem t5181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL87 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h126 h159)
    (fun h127 => Seeds.six5 (r2528 m) (Seeds.swap_first h45) (Seeds.swap_last h159) (Seeds.swap_last h0) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL203 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h159 (Seeds.swap_first h129) (Seeds.swap_first h96))
    (fun h130 => Seeds.unit72 (r2154 m) (Seeds.swap_first h79) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h45)) h130 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => L673 ctx (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h79 h0 (Seeds.swap_last h96) (Seeds.swap_first h127))
    (fun h67 => ctx.cL547 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h67 h27)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL243 (r396 m) h79 (Seeds.swap_last h7) h47 h69 h127)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL7 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h71) (Seeds.swap_first h34))

theorem t5183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL87 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h126 h159)
    (fun h127 => t5182 ctx m h0 h7 h14 h27 h34 h47 h65 h79 h96 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL203 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h159 (Seeds.swap_first h129) (Seeds.swap_first h96))
    (fun h130 => Seeds.unit107 (r2137 m) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h7) h130 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r974 m) h27 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5181 ctx m h0 h7 h14 h27 h34 h45 h79 h96 h159)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t5183 ctx m h0 h7 h14 h27 h34 h47 h65 h79 h96 h159)

theorem t5185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL174 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_first h66) (Seeds.swap_last h0) (Seeds.swap_first h98) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h181 => Seeds.five36 (r1044 m) (Seeds.swap_last h34) h120 (Seeds.swap_first h14) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h182 => ctx.cL329 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL11 (r896 m) (Seeds.swap_last h120) h140 (Seeds.swap_first h14) h184)
    (fun h185 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))

theorem t5186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => t5185 ctx m h0 h7 h14 h27 h34 h65 h66 h79 h98 h120 h140 h159)
    (fun h67 => ctx.cL547 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h67 h27)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five21 (r2408 m) (Seeds.swap_first h69) h98 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL7 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h71) (Seeds.swap_first h34))

theorem t5187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h120 : W120 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t5186 ctx m h0 h7 h14 h27 h34 h65 h79 h98 h120 h140 h159)
    (fun h141 => ctx.cL47 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h141) h65)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5188 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.six70 (r3072 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h127) (Seeds.swap_first h0) (Seeds.swap_last h27) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit72 (r617 m) h47 (Seeds.swap_last h127) (Seeds.swap_first h159) (Seeds.swap_last h0) (Seeds.swap_last h98))

theorem t5189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL87 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h126 h159)
    (fun h127 => t5188 ctx m h0 h7 h14 h27 h34 h65 h79 h98 h124 h127 h159)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => ctx.cL12 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h159) (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t5187 ctx m h0 h7 h14 h27 h34 h65 h79 h98 h120 h159)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t5189 ctx m h0 h7 h14 h27 h34 h65 h79 h98 h124 h159)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t5191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h79 : W79 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t5184 ctx m h0 h7 h14 h27 h34 h65 h79 h96 h159)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5190 ctx m h0 h7 h14 h27 h34 h65 h79 h98 h159)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t5192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h79 : W79 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL300 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h61 h79)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.five13 (r3326 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h65 => t5191 ctx m h0 h7 h14 h27 h34 h65 h79 h159)

theorem t5193 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h98 : W98 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => ctx.cL170 (r566 m) (Seeds.swap_last h98) (Seeds.swap_last h79) (Seeds.swap_last h42) (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h67 => ctx.cL547 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h67 h27)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five21 (r2408 m) (Seeds.swap_first h69) h98 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit66 (r1623 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t5194 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL342 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h96) (Seeds.swap_first h161))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5193 ctx m h0 h7 h14 h27 h34 h42 h79 h98 h140 h161)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t5195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL300 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h61 h79)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit82 (r4735 m) (Seeds.swap_last h14) h79 (Seeds.swap_first h7) h140 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h64))
    (fun h65 => t5194 ctx m h0 h7 h14 h27 h34 h42 h65 h79 h140 h161)

theorem t5196 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t5195 ctx m h0 h7 h14 h27 h34 h42 h79 h140 h161)
    (fun h141 => Seeds.unit82 (r4716 m) h7 h14 (Seeds.swap_first h42) (Seeds.swap_first h141) (Seeds.swap_first h79) (Seeds.swap_last h34))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5197 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL597 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h126) (Seeds.swap_last h79) h65)
    (fun h127 => ctx.cL342 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h161) (Seeds.swap_first h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL99 m h0 h7 h14 h27 h65 h124 h129)
    (fun h130 => Seeds.unit72 (r2154 m) (Seeds.swap_first h79) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h45)) h130 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL659 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h45) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t5197 ctx m h0 h7 h14 h27 h34 h45 h65 h79 h124 h161)
    (fun h125 => ctx.cL659 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_last h79) h125)

theorem t5199 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL300 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h61 h79)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL220 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h64)) h98 h79)
    (fun h65 => t5198 ctx m h0 h7 h14 h27 h34 h45 h65 h79 h98 h161)

theorem t5200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL123 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h45 h161 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5199 ctx m h0 h7 h14 h27 h34 h45 h79 h98 h161)
    (fun h99 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t5201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h79 : W79 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t5196 ctx m h0 h7 h14 h27 h34 h42 h79 h161)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5200 ctx m h0 h7 h14 h27 h34 h45 h79 h161)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h79 : W79 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t5192 ctx m h0 h7 h14 h27 h34 h79 h159)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t5201 ctx m h0 h7 h14 h27 h34 h79 h161)

theorem L539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h79 : W79 m) : False :=
  t5202 ctx m h0 h7 h14 h27 h34 h79

theorem t5203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => ctx.cL306 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h79) h0 (Seeds.swap_first h65) (Seeds.swap_last h120))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL73 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h138) (Seeds.swap_first h79) (Seeds.swap_first h0) (Seeds.swap_last h14))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) : False :=
  branch23 m
    (fun h138 => t5203 ctx m h0 h7 h14 h27 h46 h65 h79 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL66 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) h27 (Seeds.swap_first h0))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5205 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h65 : W65 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5204 ctx m h0 h7 h14 h27 h46 h65 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL34 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h27))
    (fun h82 => ctx.cL505 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h82) h0 h27)
    (fun h83 => Seeds.five0 (r2700 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem L488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h65 : W65 m) : False :=
  t5205 ctx m h0 h7 h14 h27 h46 h65

theorem t5206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL216 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h46 (Seeds.swap_last (Seeds.swap_first h120)) h130)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL408 (r26 m) (Seeds.swap_last h0) h31 h46 h81 h130)
    (fun h82 => ctx.cL505 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h82) h0 h27)
    (fun h83 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)

theorem t5207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h100 : W100 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5206 ctx m h0 h7 h14 h27 h31 h46 h61 h100 h120 h130 h139)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL258 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h130 h14 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => L488 ctx m h0 h7 h14 h27 h46 h65)

theorem t5208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h97 => ctx.cL342 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h46 h97)
    (fun h98 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h99 => ctx.cL20 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h100 => t5207 ctx m h0 h7 h14 h27 h31 h46 h100 h120 h130 h139)
    (fun h101 => ctx.cL20 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t5209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t5208 ctx m h0 h7 h14 h27 h31 h46 h120 h130 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL66 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) h27 (Seeds.swap_first h0))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5209 ctx m h0 h7 h14 h27 h31 h46 h120 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5210 ctx m h0 h7 h14 h27 h31 h46 h120)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem L386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h120 : W120 m) : False :=
  t5211 ctx m h0 h7 h14 h27 h46 h120

theorem t5212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL381 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_last h46) h7 h126)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL21 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h0)) h159 h126 h46)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.six86 (r1712 m) (Seeds.swap_first h0) (Seeds.swap_last h161) h139 (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h31))

theorem t5213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t5212 ctx m h0 h7 h14 h27 h31 h46 h126 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL66 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) h27 (Seeds.swap_first h0))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5213 ctx m h0 h7 h14 h27 h31 h46 h126)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem L379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h126 : W126 m) : False :=
  t5214 ctx m h0 h7 h14 h27 h46 h126

theorem t5215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h124 : W124 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL102 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h159)) h0)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL278 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h100 (Seeds.swap_last h159) h83)
    (fun h70 => Seeds.unit66 (r373 m) (Seeds.swap_first h70) (Seeds.swap_first h124) (Seeds.swap_first h159) (Seeds.swap_first h100))
    (fun h71 => Seeds.unit60 (r2101 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem t5216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => L386 ctx m h0 h7 h14 h27 h46 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t5215 ctx m h0 h14 h27 h31 h46 h61 h83 h100 h124 h159)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t5217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5216 ctx m h0 h7 h14 h27 h31 h46 h61 h83 h100 h159)
    (fun h62 => ctx.cL125 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h83) h0 h27 h62)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.five13 (r3326 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h65 => L488 ctx m h0 h7 h14 h27 h46 h65)

theorem t5218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2045 m) h79 h31 (Seeds.swap_first h159))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => ctx.cL505 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h82) h0 h27)
    (fun h83 => t5217 ctx m h0 h7 h14 h27 h31 h46 h83 h100 h159)

theorem t5219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h97 => ctx.cL342 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h46 h97)
    (fun h98 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h99 => ctx.cL20 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h100 => t5218 ctx m h0 h7 h14 h27 h31 h46 h100 h159)
    (fun h101 => ctx.cL20 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t5220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5219 ctx m h0 h7 h14 h27 h31 h46 h159)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem L325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h159 : W159 m) : False :=
  t5220 ctx m h0 h7 h14 h27 h46 h159

theorem t5221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L539 ctx m h0 h7 h14 h27 h34 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h120 : W120 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL300 m h0 h7 h14 h27 h120 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t5221 ctx m h0 h7 h14 h27 h34 h47 h159)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL637 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h47) h120)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t5222 ctx m h0 h7 h14 h27 h34 h47 h120)
    (fun h35 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h120 : W120 m) : False :=
  t5223 ctx m h0 h7 h14 h27 h47 h120

theorem t5224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => ctx.cL247 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h98))
    (fun h99 => ctx.cL24 (r4106 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h100 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5224 ctx m h0 h7 h27 h31 h47 h62 h81 h122 h158)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t5226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t5225 ctx m h0 h7 h14 h27 h47 h62 h81 h122 h158)
    (fun h159 => Seeds.six86 (r3684 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h62) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L439 ctx, L438 ctx, L673 ctx, L406 ctx, L539 ctx, L488 ctx, L386 ctx, L379 ctx, L325 ctx, L686 ctx, t5226 ctx⟩

end SevenDirections.Checked.B65
