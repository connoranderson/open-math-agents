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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 89. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B88

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL215 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W183 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL26 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W126 m → W185 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL680 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W156 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL416 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → W183 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL665 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W126 m → W161 m → False
  cL375 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W70 m → W126 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL513 : ∀ m : Model G, W0 m → W7 m → W16 m → W124 m → W126 m → W180 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL593 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W99 m → False
  cL390 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W120 m → W182 m → False
  cL641 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W128 m → False
  cL524 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W130 m → False
  cL642 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W131 m → False
  cL679 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W158 m → W182 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL349 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W127 m → W143 m → False
  cL575 : ∀ m : Model G, W0 m → W7 m → W32 m → W80 m → W131 m → W183 m → False
  cL339 : ∀ m : Model G, W0 m → W7 m → W100 m → W124 m → W157 m → W182 m → False
  cL514 : ∀ m : Model G, W0 m → W7 m → W125 m → W129 m → W139 m → W160 m → False
  cL569 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W120 m → W160 m → False
  cL695 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W120 m → W131 m → False
  cL457 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W34 m → W71 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL709 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W101 m → W130 m → False
  cL419 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W70 m → W98 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL578 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W70 m → W180 m → False
  cL579 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W70 m → W183 m → False
  cL635 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W96 m → W129 m → False
  cL656 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W98 m → W122 m → False
  cL712 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W42 m → W141 m → False
  cL508 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W45 m → W122 m → W138 m → False
  cL626 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W69 m → W127 m → False
  cL699 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W71 m → W130 m → False
  cL441 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W47 m → W70 m → W126 m → False
  cL655 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W69 m → W126 m → W141 m → False
  cL425 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W81 m → W130 m → False
  cL493 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W123 m → False
  cL430 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W98 m → W183 m → False
  cL405 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W82 m → W139 m → False
  ct7010 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W66 m → W82 m → W97 m → W129 m → W181 m → False

theorem t6936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h126 : W126 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL438 (r126 m) h7 h0 (Seeds.swap_last h14) h61 (Seeds.swap_first h29) h180)
    (fun h62 => ctx.cL394 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h33)) h62 h29)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cL34 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h7 (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => t6936 ctx m h0 h7 h14 h29 h33 h70 h126 h180)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L578 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h180 : W180 m) : False :=
  t6937 ctx m h0 h7 h14 h29 h33 h70 h180

theorem t6938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h126 : W126 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL679 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h126 (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h183) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit59 (r2382 m) (Seeds.swap_last h83) (Seeds.swap_first h33) (Seeds.swap_last h70) (Seeds.swap_last h29) h126)

theorem t6939 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h79 : W79 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => ctx.cL329 (r566 m) (Seeds.swap_last h98) (Seeds.swap_last h79) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL329 (r2714 m) (Seeds.swap_last h100) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h101 => ctx.cL548 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t6940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h83 : W83 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => ctx.cL64 (r60 m) h42 h7 (Seeds.swap_first h29) h33 h83 (Seeds.swap_first h70))
    (fun h43 => ctx.cL215 m h0 h7 h14 h29 h43 h70 h183)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => ctx.cL650 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h129))
    (fun h47 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t6941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6939 ctx m h7 h29 h33 h70 h79 h183)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t6940 ctx m h0 h7 h14 h29 h33 h70 h83 h129 h183)

theorem t6942 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => t6938 ctx m h0 h7 h14 h29 h33 h70 h126 h183)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6941 ctx m h0 h7 h14 h29 h33 h70 h129 h183)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L579 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h183 : W183 m) : False :=
  t6942 ctx m h0 h7 h14 h29 h33 h70 h183

theorem t6943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h66 : W66 m) (h81 : W81 m) : False :=
  branch26 m
    (fun h156 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL540 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h66 h160)
    (fun h161 => ctx.cL349 (r2934 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h29) (Seeds.swap_first h81) (Seeds.swap_last h161) h66 h34)

theorem t6944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h66 : W66 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6943 ctx m h0 h7 h14 h29 h34 h62 h66 h81)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))

theorem t6945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h64 : W64 m) (h66 : W66 m) (h96 : W96 m) : False :=
  branch20 m
    (fun h120 => ctx.cL147 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h0 h96 h34)
    (fun h121 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t6944 ctx m h0 h7 h14 h29 h34 h62 h66 h129)
    (fun h63 => ctx.cL520 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h66 h96 h129)
    (fun h64 => t6945 ctx m h0 h7 h29 h34 h64 h66 h96)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h96 : W96 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => ctx.cL331 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h14) (Seeds.swap_last h7))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t6947 ctx m h0 h7 h14 h29 h62 h71 h96)
    (fun h63 => Seeds.six1 (r1574 m) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h7) h129 h81 h63)
    (fun h64 => ctx.cL375 (r2648 m) h71 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h64) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL513 (r2648 m) h71 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h7))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6948 ctx m h0 h7 h14 h29 h34 h71 h81 h96 h129)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))

theorem t6950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => t6946 ctx m h0 h7 h14 h29 h34 h66 h96 h129)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t6949 ctx m h0 h7 h14 h29 h34 h71 h96 h129)

theorem L635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h96 : W96 m) (h129 : W129 m) : False :=
  t6950 ctx m h0 h7 h14 h29 h34 h96 h129

theorem t6951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => ctx.cL349 (r2934 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h29) (Seeds.swap_first h81) (Seeds.swap_last h161) h66 h34)
    (fun h67 => ctx.cL665 (r902 m) h138 h122 (Seeds.swap_first h7) h161 (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r1387 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL365 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)) h138 h71)

theorem t6952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL66 (r1112 m) h122 h138 h160 (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h161 => t6951 ctx m h0 h7 h14 h29 h34 h62 h81 h122 h138 h161)

theorem t6953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => ctx.cL542 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h29))
    (fun h127 => ctx.cL542 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last h29) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r2783 m) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)) h98 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h130 => ctx.cL390 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h62))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => t6952 ctx m h0 h7 h14 h29 h34 h62 h81 h122 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => t6953 ctx m h0 h7 h14 h29 h34 h62 h81 h98 h122 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch21 m
    (fun h126 => ctx.cL498 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_last h62) (Seeds.swap_last h0) (Seeds.swap_first h83) (Seeds.swap_first h126))
    (fun h127 => ctx.cL542 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last h29) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h130 => Seeds.six35 (r1806 m) (Seeds.swap_last h130) (Seeds.swap_last h83) (Seeds.swap_first h29) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14) h67)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h83 : W83 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch11 m
    (fun h66 => ctx.cL92 m h0 h7 h14 h29 h66 h83 h98)
    (fun h67 => t6955 ctx m h0 h7 h14 h29 h34 h62 h67 h83 h98 h122)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit73 (r3400 m) h83 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL573 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h71 h83)

theorem t6957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6954 ctx m h0 h7 h14 h29 h34 h62 h81 h98 h122)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6956 ctx m h0 h7 h14 h29 h34 h62 h83 h98 h122)

theorem t6958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t6957 ctx m h0 h7 h14 h29 h34 h62 h98 h122)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h98 : W98 m) (h122 : W122 m) : False :=
  t6958 ctx m h0 h7 h14 h29 h34 h98 h122

theorem t6959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL238 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h35))
    (fun h121 => ctx.cL342 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last h35) (Seeds.swap_first h42))
    (fun h122 => ctx.cL499 m h0 h7 h14 h122 h141 h156)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t6959 ctx m h0 h7 h14 h29 h35 h42 h141 h156)
    (fun h157 => ctx.cL329 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h42) (Seeds.swap_last h35))
    (fun h158 => ctx.cL329 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h29))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem L712 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h35 : W35 m) (h42 : W42 m) (h141 : W141 m) : False :=
  t6960 ctx m h0 h7 h14 h29 h35 h42 h141

theorem t6961 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five36 (r3144 m) (Seeds.swap_first h122) (Seeds.swap_last h83) h156 (Seeds.swap_last h14) h31)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL399 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last h45) (Seeds.swap_last h138) (Seeds.swap_first h31) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL457 (r1152 m) (Seeds.swap_last h45) h138 (Seeds.swap_first h160) h7 (Seeds.swap_last (Seeds.swap_first h29)) h31)
    (fun h161 => ctx.cL278 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 h138 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h62)) h31)

theorem t6962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => ctx.cL597 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h31) (Seeds.swap_first h29))
    (fun h83 => t6961 ctx m h7 h14 h29 h31 h45 h62 h83 h122 h138)

theorem t6963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h62 : W62 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL525 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h160) (Seeds.swap_last h45) (Seeds.swap_last h29))
    (fun h161 => ctx.cL310 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t6964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL593 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last h138) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h130 => t6963 ctx m h0 h14 h29 h34 h45 h62 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6964 ctx m h0 h7 h14 h29 h34 h45 h62 h83 h138)

theorem t6966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6962 ctx m h0 h7 h14 h29 h31 h45 h62 h122 h138)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => t6965 ctx m h0 h7 h14 h29 h34 h45 h62 h122 h138)
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t6967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t6966 ctx m h0 h7 h14 h29 h45 h62 h122 h138)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h122 : W122 m) (h138 : W138 m) : False :=
  t6967 ctx m h0 h7 h14 h29 h45 h122 h138

theorem t6968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL695 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h97 (Seeds.swap_last (Seeds.swap_first h127)) h14 h45)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL6 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45 h7)
    (fun h100 => ctx.cL654 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h14))
    (fun h101 => ctx.cL177 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t6969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t6968 ctx m h0 h7 h14 h31 h45 h69 h127 h138 h158)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL138 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h141) (Seeds.swap_last h27) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t6969 ctx m h0 h7 h14 h27 h31 h45 h69 h127 h158)
    (fun h159 => ctx.cL20 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) h31)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL514 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h127) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h69)))

theorem t6971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL695 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h97 (Seeds.swap_last (Seeds.swap_first h127)) h14 h45)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL6 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45 h7)
    (fun h100 => ctx.cL654 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h14))
    (fun h101 => ctx.cL601 (r480 m) h14 (Seeds.swap_last h31) h45 (Seeds.swap_first h101) h7 h29)

theorem t6972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t6971 ctx m h0 h7 h14 h29 h31 h45 h69 h127 h158)
    (fun h159 => ctx.cL20 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) h31)
    (fun h160 => ctx.cL186 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h29) (Seeds.swap_last h45))
    (fun h161 => ctx.cL514 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h127) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h69)))

theorem t6973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL49 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h7 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h27 => t6970 ctx m h0 h7 h14 h27 h31 h45 h69 h127)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => t6972 ctx m h0 h7 h14 h29 h31 h45 h69 h127)

theorem L626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h127 : W127 m) : False :=
  t6973 ctx m h0 h7 h14 h31 h45 h69 h127

theorem t6974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h71 : W71 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => Seeds.five32 (r540 m) (Seeds.swap_last h31) (Seeds.swap_first h71) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) h120)
    (fun h121 => Seeds.unit60 (r663 m) h71 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h122 => ctx.cL642 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h45) (Seeds.swap_first h0) h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL641 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h45) (Seeds.swap_first h0) (Seeds.swap_last h124))
    (fun h125 => ctx.cL524 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h45) (Seeds.swap_first h0) (Seeds.swap_last h125))

theorem t6975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h71 : W71 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL296 (r26 m) (Seeds.swap_last h0) h31 h14 h45 h71 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t6974 ctx m h0 h7 h14 h31 h45 h71 h130 h140)
    (fun h141 => ctx.cL243 (r252 m) h31 (Seeds.swap_last h0) h71 h45 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h71 : W71 m) (h130 : W130 m) : False :=
  t6975 ctx m h0 h7 h14 h31 h45 h71 h130

theorem t6976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h79 : W79 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.five36 (r320 m) h98 (Seeds.swap_last h0) (Seeds.swap_first h47) (Seeds.swap_first h126) (Seeds.swap_last h141))
    (fun h99 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h100 => ctx.cL121 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t6977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.five13 (r1586 m) (Seeds.swap_first h126) (Seeds.swap_first h7) h140 h79 (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h141 => t6976 ctx m h0 h7 h14 h31 h47 h79 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.six82 (r2576 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h31) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h181 => ctx.cL24 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h181) (Seeds.swap_first h7))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL126 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h70) h126 (Seeds.swap_last h124) (Seeds.swap_last h183))
    (fun h184 => ctx.cL448 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h31) (Seeds.swap_last h81) (Seeds.swap_first h184))
    (fun h185 => ctx.cL26 m h0 h7 h14 h31 h70 h126 h185)

theorem t6979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => ctx.cL637 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h47) h120)
    (fun h121 => ctx.cL704 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) (Seeds.swap_last h47) (Seeds.swap_first h31) (Seeds.swap_last h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t6978 ctx m h0 h7 h14 h28 h31 h47 h70 h81 h124 h126)
    (fun h125 => Seeds.five21 (r3840 m) (Seeds.swap_first h70) (Seeds.swap_last h31) (Seeds.swap_first h47) (Seeds.swap_first h7) (Seeds.swap_last h125))

theorem t6980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL682 m h0 h7 h14 h26 h31 h47)
    (fun h27 => ctx.cL416 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h31) h126 (Seeds.swap_last h47) (Seeds.swap_first h81))
    (fun h28 => t6979 ctx m h0 h7 h14 h28 h31 h47 h70 h81 h126)
    (fun h29 => Seeds.five2 (r534 m) (Seeds.swap_last h31) (Seeds.swap_last h14) (Seeds.swap_first h47) h29)

theorem t6981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6977 ctx m h0 h7 h14 h31 h47 h79 h126)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6980 ctx m h0 h7 h14 h31 h47 h70 h81 h126)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h126 : W126 m) : False :=
  t6981 ctx m h0 h7 h14 h31 h47 h70 h126

theorem t6982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL680 m h0 h7 h14 h31 h79 h156)
    (fun h157 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h158 => ctx.cL339 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h158)) h69 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h159 => Seeds.unit60 (r628 m) h69 h141 h159)
    (fun h160 => ctx.cL333 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h0) (Seeds.swap_last h69))
    (fun h161 => ctx.cL61 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79) (Seeds.swap_first h161) (Seeds.swap_last h126))

theorem t6983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h69 : W69 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL312 (r84 m) (Seeds.swap_last h42) h14 h7 h69 (Seeds.swap_last h61) (Seeds.swap_first h141))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t6982 ctx m h0 h7 h14 h31 h42 h64 h69 h79 h125 h126 h141)
    (fun h65 => ctx.cL62 (r84 m) (Seeds.swap_last h42) h14 h0 (Seeds.swap_first h65) (Seeds.swap_first h141) (Seeds.swap_last h126))

theorem t6984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h69 : W69 m) (h79 : W79 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL46 (r878 m) h126 h121 (Seeds.swap_first h0) h141 (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h69))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => t6983 ctx m h0 h7 h14 h31 h42 h69 h79 h125 h126 h141)

theorem t6985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h69 : W69 m) (h79 : W79 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t6984 ctx m h0 h7 h14 h31 h42 h69 h79 h126 h141)
    (fun h43 => Seeds.five3 (r722 m) h31 h43 h141 h69)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => L626 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h79 h69 h45 h141)
    (fun h46 => ctx.cL672 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_last h79) (Seeds.swap_last h69) (Seeds.swap_last h141))
    (fun h47 => ctx.cL296 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h69 h47 (Seeds.swap_last (Seeds.swap_first h126)))

theorem t6986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h69 : W69 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6985 ctx m h0 h7 h14 h31 h69 h79 h126 h141)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL431 m h0 h7 h14 h31 h82 h141)
    (fun h83 => ctx.cL333 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h126 (Seeds.swap_first h83) h7)

theorem L655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h69 : W69 m) (h126 : W126 m) (h141 : W141 m) : False :=
  t6986 ctx m h0 h7 h14 h31 h69 h126 h141

theorem t6987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h81 : W81 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.five13 (r890 m) h138 (Seeds.swap_first h0) h130 h31 (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h139 => Seeds.six8 (r3440 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => L699 ctx (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h81 : W81 m) (h130 : W130 m) : False :=
  t6987 ctx m h0 h7 h14 h31 h71 h81 h130

theorem t6988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h123 : W123 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => ctx.cL138 (r420 m) h97 (Seeds.swap_last h25) (Seeds.swap_first h64) h42 (Seeds.swap_last h0) h14)
    (fun h98 => Seeds.six87 (r84 m) h123 h25 h33 h0 (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h67) (Seeds.swap_last h98) h14)
    (fun h99 => ctx.cL20 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_first h99))
    (fun h100 => ctx.cL415 (r2168 m) (Seeds.swap_first h25) (Seeds.swap_first h33) (Seeds.swap_last h0) h100 (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h101 => ctx.cL709 m h0 h7 h14 h25 h42 h101 h130)

theorem t6989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h82 => t6988 ctx m h0 h7 h14 h25 h33 h42 h64 h67 h82 h123 h130 h184)
    (fun h83 => ctx.cL68 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67 (Seeds.swap_first h83))

theorem t6990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.six86 (r3662 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h64) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h25) (Seeds.swap_last h0))
    (fun h184 => t6989 ctx m h0 h7 h14 h25 h33 h42 h64 h67 h123 h130 h184)
    (fun h185 => ctx.cL540 m h0 h7 h14 h25 h42 h185)

theorem t6991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h82 => ctx.cL349 (r2208 m) (Seeds.swap_last (Seeds.swap_first h25)) h65 (Seeds.swap_first h33) (Seeds.swap_last h184) h42 h82)
    (fun h83 => ctx.cL68 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67 (Seeds.swap_first h83))

theorem t6992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => ctx.cL394 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h65 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t6991 ctx m h0 h7 h14 h25 h33 h42 h65 h67 h123 h130 h184)
    (fun h185 => ctx.cL540 m h0 h7 h14 h25 h42 h185)

theorem t6993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL387 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h67 h33)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t6990 ctx m h0 h7 h14 h25 h33 h42 h64 h67 h123 h130)
    (fun h65 => t6992 ctx m h0 h7 h14 h25 h33 h42 h65 h67 h123 h130)

theorem t6994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t6993 ctx m h0 h7 h14 h25 h33 h42 h67 h123 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6994 ctx m h0 h7 h14 h25 h33 h42 h67 h123)
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL424 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 (Seeds.swap_first h123) h67)
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem L493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) : False :=
  t6995 ctx m h0 h7 h14 h33 h42 h67 h123

theorem t6996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h62 : W62 m) (h98 : W98 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => ctx.cL138 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_last h66) h62)
    (fun h67 => Seeds.unit6 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => Seeds.six5 m h140 h42 h70 h98 h14 h7)
    (fun h71 => Seeds.six14 (r3924 m) h0 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h140) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t6997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL497 (r4158 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h7))
    (fun h62 => t6996 ctx m h0 h7 h14 h33 h42 h62 h98 h140 h183)
    (fun h63 => ctx.cL575 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h7) (Seeds.swap_last h63))
    (fun h64 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t6998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL427 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.six4 (r3924 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h33)) h0 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h42))
    (fun h161 => t6997 ctx m h0 h7 h14 h33 h42 h98 h140 h161 h183)

theorem t6999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h140 => t6998 ctx m h0 h7 h14 h33 h42 h98 h140 h183)
    (fun h141 => Seeds.unit59 (r820 m) h183 (Seeds.swap_last (Seeds.swap_first h42)) h141 h33 h7)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h183 : W183 m) : False :=
  t6999 ctx m h0 h7 h14 h33 h42 h98 h183

theorem t7000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h96 : W96 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL126 (r1260 m) h158 (Seeds.swap_last h33) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h67 => ctx.cL672 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h67) (Seeds.swap_last h43) (Seeds.swap_last h33) (Seeds.swap_last h139))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t7001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h96 : W96 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL569 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h63 (Seeds.swap_first h139) h43 h33)
    (fun h64 => ctx.cL87 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h43 h33)
    (fun h65 => t7000 ctx m h0 h14 h33 h43 h65 h82 h96 h139 h158)

theorem t7002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t7001 ctx m h0 h7 h14 h33 h43 h82 h96 h139 h158)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL14 (r482 m) h14 (Seeds.swap_last h43) h33 (Seeds.swap_first h99))
    (fun h100 => ctx.cL246 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h43) (Seeds.swap_last h33) (Seeds.swap_first h100) (Seeds.swap_last h139))
    (fun h101 => Seeds.five7 (r3686 m) (Seeds.swap_first h101) (Seeds.swap_first h82) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t7003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit111 (r1346 m) h139 h161 h180 h33 (Seeds.swap_first h7) (Seeds.swap_last h98))
    (fun h99 => ctx.cL14 (r482 m) h14 (Seeds.swap_last h43) h33 (Seeds.swap_first h99))
    (fun h100 => ctx.cL246 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h43) (Seeds.swap_last h33) (Seeds.swap_first h100) (Seeds.swap_last h139))
    (fun h101 => Seeds.five7 (r3686 m) (Seeds.swap_first h101) (Seeds.swap_first h82) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t7004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL601 (r920 m) (Seeds.swap_last h126) h139 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last h33) (Seeds.swap_first h43))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six73 (r3296 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h181) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82))
    (fun h130 => Seeds.unit6 (r1880 m) (Seeds.swap_last h181) h130 h161)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t7005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t7003 ctx m h0 h7 h14 h28 h33 h43 h82 h139 h161 h180)
    (fun h181 => t7004 ctx m h0 h7 h14 h28 h33 h43 h82 h139 h161 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t7006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t7002 ctx m h0 h7 h14 h28 h33 h43 h82 h139 h158)
    (fun h159 => ctx.cL20 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 h43)
    (fun h160 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h161 => t7005 ctx m h0 h7 h14 h28 h33 h43 h82 h139 h161)

theorem t7007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL687 m h0 h7 h14 h25 h43 h139)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => t7006 ctx m h0 h7 h14 h28 h33 h43 h82 h139)
    (fun h29 => ctx.cL68 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h43) (Seeds.swap_last h139) h7 (Seeds.swap_first h29))

theorem L405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) : False :=
  t7007 ctx m h0 h7 h14 h33 h43 h82 h139

theorem t7008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h97 : W97 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => ctx.cL679 (r1260 m) h158 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h159 => ctx.cL597 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h159 h181)
    (fun h160 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t7009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL419 (r158 m) h66 h61 h0 h82 (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t7008 ctx m h0 h7 h14 h29 h33 h42 h63 h82 h97 h181)
    (fun h64 => Seeds.unit6 (r1814 m) h64 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h65 => Seeds.six42 (r2568 m) (Seeds.swap_first h97) (Seeds.swap_first h33) h42 (Seeds.swap_last h82) (Seeds.swap_last h65) (Seeds.swap_last h14) (Seeds.swap_first h66))

theorem t7010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.five35 (r3270 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h181) (Seeds.swap_first h42) (Seeds.swap_last h82) h14)
    (fun h29 => t7009 ctx m h0 h7 h14 h29 h33 h42 h66 h82 h97 h181)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L578 ctx, L579 ctx, L635 ctx, L656 ctx, L712 ctx, L508 ctx, L626 ctx, L699 ctx, L441 ctx, L655 ctx, L425 ctx, L493 ctx, L430 ctx, L405 ctx, t7010 ctx⟩

end SevenDirections.Checked.B88
