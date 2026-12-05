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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 86. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B85

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL81 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W45 m → W67 m → W130 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  ct5089 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W65 m → W82 m → W97 m → W123 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL686 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W120 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL544 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W141 m → W185 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL357 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W122 m → W160 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL486 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W160 m → False
  cL665 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W126 m → W161 m → False
  cL713 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W125 m → W161 m → False
  cL543 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W67 m → W139 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False
  cL335 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → W158 m → False
  cL364 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W160 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL666 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W138 m → W161 m → False
  cL343 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W69 m → W82 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL612 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W83 m → W129 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  ct6700 : ∀ m : Model G, W0 m → W8 m → W29 m → W60 m → W67 m → W124 m → W185 m → False
  ct6708 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W67 m → W97 m → W124 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL614 : ∀ m : Model G, W0 m → W8 m → W29 m → W100 m → W124 m → W182 m → False
  cL421 : ∀ m : Model G, W0 m → W8 m → W29 m → W101 m → W123 m → W182 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL403 : ∀ m : Model G, W0 m → W8 m → W32 m → W65 m → W101 m → W126 m → False
  cL644 : ∀ m : Model G, W0 m → W8 m → W34 m → W61 m → W129 m → W181 m → False
  cL580 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W99 m → W142 m → False
  cL674 : ∀ m : Model G, W0 m → W8 m → W61 m → W131 m → W140 m → W185 m → False
  cL418 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W34 m → W66 m → W81 m → False
  cL576 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W97 m → False
  cL697 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W43 m → W64 m → False
  cL709 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W101 m → W130 m → False
  cL670 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W64 m → W82 m → False
  ct6784 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W123 m → W130 m → False

theorem t6709 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL448 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_last h44) (Seeds.swap_last h63) h185)
    (fun h45 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h46 => ctx.cL20 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h47 => Seeds.five35 (r3038 m) (Seeds.swap_first h124) (Seeds.swap_last h47) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h67))

theorem t6710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL659 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h8 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h34 => Seeds.unit107 (r687 m) (Seeds.swap_last h185) (Seeds.swap_first h156) h67 (Seeds.swap_last h8) (Seeds.swap_first h34))
    (fun h35 => t6709 ctx m h8 h29 h35 h63 h67 h98 h124 h156 h185)

theorem t6711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t6710 ctx m h0 h8 h29 h63 h67 h98 h124 h156 h185)
    (fun h157 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL187 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6712 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.ct6708 m h0 h8 h29 h63 h67 h97 h124 h185)
    (fun h98 => t6711 ctx m h0 h8 h29 h63 h67 h98 h124 h185)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL29 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t6713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h67 : W67 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => ctx.ct6700 m h0 h8 h29 h60 h67 h124 h185)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t6712 ctx m h0 h8 h29 h63 h67 h124 h185)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h67 : W67 m) (h124 : W124 m) (h185 : W185 m) : False :=
  t6713 ctx m h0 h8 h29 h67 h124 h185

theorem t6714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL573 (r1512 m) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last h129) (Seeds.swap_first h47) h29)
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL673 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h8)) h185 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h131))

theorem t6715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL246 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h46 => ctx.cL544 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h13)) h0)
    (fun h47 => t6714 ctx m h0 h8 h13 h29 h47 h61 h98 h124 h139 h156 h185)

theorem t6716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL329 (r1832 m) h124 (Seeds.swap_first h138) h185 h156)
    (fun h139 => t6715 ctx m h0 h8 h13 h29 h61 h81 h98 h124 h139 h156 h185)
    (fun h140 => ctx.cL672 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL494 (r132 m) h13 h0 (Seeds.swap_last h8) h81 h98 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t6716 ctx m h0 h8 h13 h29 h61 h81 h98 h124 h156 h185)
    (fun h14 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => Seeds.five37 (r2004 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h16 => ctx.cL448 m h0 h8 h16 h29 h98)
    (fun h17 => ctx.cL364 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_last h185) (Seeds.swap_last h8) h17)

theorem t6718 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h34 : W34 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL612 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_first h0) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h34))
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t6719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL671 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h29))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL659 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h8 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h34 => t6718 ctx m h0 h8 h29 h34 h61 h98 h124 h160 h185)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t6720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t6717 ctx m h0 h8 h29 h61 h81 h98 h124 h156 h185)
    (fun h157 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t6719 ctx m h0 h8 h29 h61 h98 h124 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r1832 m) h124 (Seeds.swap_first h138) h185 h156)
    (fun h157 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL713 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => ctx.cL177 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h124 h140 (Seeds.swap_first h61) h82)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL643 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h0) h129)
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL673 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h61)))

theorem t6723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t6721 ctx m h0 h8 h29 h98 h124 h138 h185)
    (fun h139 => ctx.cL81 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h8)) h185 (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h0))
    (fun h140 => t6722 ctx m h0 h8 h29 h61 h82 h98 h124 h140 h185)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => ctx.cL186 (r180 m) h78 (Seeds.swap_last h8) h61 h0 (Seeds.swap_last h98) h185)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t6720 ctx m h0 h8 h29 h61 h81 h98 h124 h185)
    (fun h82 => t6723 ctx m h0 h8 h29 h61 h82 h98 h124 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL486 (r1478 m) (Seeds.swap_first h66) h63 h0 (Seeds.swap_last h8) (Seeds.swap_last h124) (Seeds.swap_first h46))
    (fun h67 => L377 ctx m h0 h8 h29 h67 h124 h185)
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL643 (r1688 m) h63 (Seeds.swap_last h70) h0 h185 h98 h29)
    (fun h71 => ctx.cL659 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last h71) (Seeds.swap_last h46))

theorem t6726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h47 : W47 m) (h63 : W63 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL241 (r1478 m) (Seeds.swap_first h66) h63 h0 h81 (Seeds.swap_first h185) (Seeds.swap_last h124) h29)
    (fun h67 => L377 ctx m h0 h8 h29 h67 h124 h185)
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL643 (r1688 m) h63 (Seeds.swap_last h70) h0 h185 h98 h29)
    (fun h71 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t6727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h47 : W47 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => ctx.cL357 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h124)) h98 (Seeds.swap_last h47) h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t6726 ctx m h0 h8 h29 h47 h63 h81 h98 h124 h185)
    (fun h82 => ctx.cL6 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_last h0))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => t6725 ctx m h0 h8 h29 h46 h63 h98 h124 h185)
    (fun h47 => t6727 ctx m h0 h8 h29 h47 h63 h98 h124 h156 h185)

theorem t6729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h139 => t6728 ctx m h0 h8 h29 h63 h98 h124 h139 h156 h185)
    (fun h140 => ctx.cL672 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) h140 (Seeds.swap_first h0))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.five21 (r30 m) (Seeds.swap_last h0) (Seeds.swap_first h63) h98 h156 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6730 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t6729 ctx m h0 h8 h29 h63 h98 h124 h156 h185)
    (fun h157 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL187 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.five2 (r3200 m) h185 (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h61 => t6724 ctx m h0 h8 h29 h61 h98 h124 h185)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t6730 ctx m h0 h8 h29 h63 h98 h124 h185)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  t6731 ctx m h0 h8 h29 h98 h124 h185

theorem t6732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h100 : W100 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => ctx.cL14 (r2522 m) h29 (Seeds.swap_last h100) h60 (Seeds.swap_first h182))
    (fun h61 => ctx.cL59 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last h100))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h100 : W100 m) (h124 : W124 m) (h182 : W182 m) : False :=
  t6732 ctx m h0 h8 h29 h100 h124 h182

theorem t6733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h81 : W81 m) (h101 : W101 m) (h123 : W123 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL667 m h0 h8 h29 h66 h123 h182)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL47 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last h46))
    (fun h69 => Seeds.five18 (r1034 m) (Seeds.swap_last h156) h46 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL225 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h123)) h182 (Seeds.swap_last h0) h71)

theorem t6734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h101 : W101 m) (h123 : W123 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL84 (r386 m) (Seeds.swap_last h8) h78 (Seeds.swap_last h61) h46 (Seeds.swap_first h29) h0 (Seeds.swap_last h123))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.five2 (r1760 m) h182 h123 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t6733 ctx m h0 h8 h29 h46 h61 h81 h101 h123 h156 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6735 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h101 : W101 m) (h123 : W123 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => L377 ctx (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44))
    (fun h45 => ctx.cL277 (r3012 m) (Seeds.swap_first h45) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h0))
    (fun h46 => t6734 ctx m h0 h8 h29 h46 h61 h101 h123 h156 h182)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t6736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h101 : W101 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t6735 ctx m h0 h8 h29 h61 h101 h123 h156 h182)
    (fun h157 => ctx.cL343 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h61) h182 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h157) (Seeds.swap_last h101))
    (fun h158 => ctx.cL14 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h101 : W101 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => ctx.cL14 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h61 => t6736 ctx m h0 h8 h29 h61 h101 h123 h182)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h101 : W101 m) (h123 : W123 m) (h182 : W182 m) : False :=
  t6737 ctx m h0 h8 h29 h101 h123 h182

theorem t6738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h47 : W47 m) (h78 : W78 m) (h121 : W121 m) (h129 : W129 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r152 m) h66 h78)
    (fun h67 => Seeds.six19 (r3060 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h15) (Seeds.swap_last h47) (Seeds.swap_last h185) (Seeds.swap_last h121) h78)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => ctx.cL254 (r722 m) (Seeds.swap_first h0) h15 h8 h32 h121 h69)
    (fun h70 => ctx.cL197 (r722 m) (Seeds.swap_first h0) h15 h8 h32 h121 h70)
    (fun h71 => ctx.cL335 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h0) (Seeds.swap_first h142) (Seeds.swap_first h47))

theorem t6739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h78 : W78 m) (h121 : W121 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1343 m) h25 (Seeds.swap_last h78) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => ctx.cL165 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_first h121) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL117 (r24 m) (Seeds.swap_last h0) h25 h32 h15 h47 h183)
    (fun h184 => ctx.cL20 (r3920 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h184) h121)
    (fun h185 => t6738 ctx m h0 h8 h15 h32 h47 h78 h121 h129 h142 h185)

theorem t6740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h78 : W78 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => ctx.cL637 (r24 m) (Seeds.swap_last h0) h25 h8 h47 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t6739 ctx m h0 h8 h15 h25 h32 h47 h78 h121 h129 h142)
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => ctx.cL177 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) (Seeds.swap_last h15) (Seeds.swap_first h131) h8 (Seeds.swap_last h121))

theorem t6741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => t6740 ctx m h0 h8 h15 h25 h32 h47 h78 h121 h142)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six66 (r446 m) (Seeds.swap_last h8) (Seeds.swap_last h0) (Seeds.swap_first h15) (Seeds.swap_last h32) h47 (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h81 => ctx.cL14 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t6742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => ctx.cL311 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h0 h47 (Seeds.swap_last h32) (Seeds.swap_first h121))
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => ctx.cL51 (r24 m) (Seeds.swap_last h0) h25 h32 h8 h16 (Seeds.swap_first h63) h121)
    (fun h64 => ctx.cL440 (r24 m) (Seeds.swap_last h0) h25 h8 h16 h64 h142)
    (fun h65 => ctx.cL291 (r24 m) (Seeds.swap_last h0) h25 h8 h65 h121 h142)

theorem t6743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL637 (r2 m) h0 h13 h32 (Seeds.swap_first h47) h121)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t6741 ctx m h0 h8 h15 h25 h32 h47 h121 h142)
    (fun h16 => t6742 ctx m h0 h8 h16 h25 h32 h47 h121 h142)
    (fun h17 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t6744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h47 : W47 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6743 ctx m h0 h8 h25 h32 h47 h121 h142)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL686 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_last h47) (Seeds.swap_last h121) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h29 => ctx.cL20 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) h29)

theorem L429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h47 : W47 m) (h121 : W121 m) (h142 : W142 m) : False :=
  t6744 ctx m h0 h8 h32 h47 h121 h142

theorem t6745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.six25 (r972 m) (Seeds.swap_first h25) h65 h121 h8 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL3 (r360 m) h8 (Seeds.swap_last h25) h101 (Seeds.swap_last h123))
    (fun h124 => ctx.cL276 (r24 m) (Seeds.swap_last h0) h25 h32 h8 h65 h124)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h32 : W32 m) (h65 : W65 m) (h101 : W101 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t6745 ctx m h0 h8 h25 h32 h65 h67 h101 h126)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => ctx.cL650 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_first h126) (Seeds.swap_last h32) (Seeds.swap_last h8))
    (fun h70 => ctx.cL16 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70) (Seeds.swap_last h0))
    (fun h71 => Seeds.unit6 (r3444 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t6747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h65 : W65 m) (h101 : W101 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6746 ctx m h0 h8 h25 h32 h65 h101 h126)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL197 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h8 h126 h65)
    (fun h28 => Seeds.five2 (r72 m) h32 h0 h28 (Seeds.swap_first h101))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h65 : W65 m) (h101 : W101 m) (h126 : W126 m) : False :=
  t6747 ctx m h0 h8 h32 h65 h101 h126

theorem t6748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h34 : W34 m) (h120 : W120 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL20 (r3036 m) (Seeds.swap_first h139) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h140 => ctx.cL20 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_first h8))
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => ctx.cL20 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h143 => ctx.cL619 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h143) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t6749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h61 : W61 m) (h120 : W120 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL329 (r2 m) h0 h13 h34 h129)
    (fun h14 => t6748 ctx m h0 h8 h14 h34 h120 h129 h181)
    (fun h15 => ctx.cL648 (r722 m) (Seeds.swap_first h0) h15 h8 h34 h129 h61)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL645 (r1718 m) h129 (Seeds.swap_first h120) h181 (Seeds.swap_first h61) (Seeds.swap_last h17) (Seeds.swap_last h34))

theorem t6750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h61 : W61 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t6749 ctx m h0 h8 h34 h61 h120 h129 h181)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => ctx.cL612 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_first h0) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h34))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h61 : W61 m) (h129 : W129 m) (h181 : W181 m) : False :=
  t6750 ctx m h0 h8 h34 h61 h129 h181

theorem t6751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r2592 m) (Seeds.swap_last h99) (Seeds.swap_first h156) h42)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL666 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h8 (Seeds.swap_last h0) (Seeds.swap_first h63))
    (fun h45 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit61 (r2814 m) (Seeds.swap_last h34) (Seeds.swap_first h25) (Seeds.swap_first h156) (Seeds.swap_last h47) (Seeds.swap_last h8))

theorem t6752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h124 : W124 m) (h142 : W142 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => ctx.cL278 (r24 m) (Seeds.swap_last h0) h25 h34 h8 h78 h124)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit80 (r3042 m) (Seeds.swap_last h63) (Seeds.swap_last h80) (Seeds.swap_first h0) (Seeds.swap_first h99) (Seeds.swap_last h142) (Seeds.swap_first h157))
    (fun h81 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h82 => ctx.cL20 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h124 : W124 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL24 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h157) (Seeds.swap_first h181) (Seeds.swap_first h8))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => ctx.cL665 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h184 (Seeds.swap_last (Seeds.swap_first h8)) h99 (Seeds.swap_last h34))
    (fun h185 => t6752 ctx m h0 h8 h25 h34 h63 h99 h124 h142 h157 h185)

theorem t6754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL497 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h157) (Seeds.swap_last h34))
    (fun h121 => ctx.cL166 (r1016 m) (Seeds.swap_last h121) h157 (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h0)) h142 (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t6753 ctx m h0 h8 h25 h34 h63 h99 h124 h142 h157)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => t6751 ctx m h0 h8 h25 h34 h63 h99 h156)
    (fun h157 => t6754 ctx m h0 h8 h25 h34 h63 h99 h142 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit60 (r626 m) h63 h142 h160)
    (fun h161 => Seeds.unit66 (r487 m) (Seeds.swap_first h63) (Seeds.swap_first h142) (Seeds.swap_first h161) h99)

theorem t6756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6755 ctx m h0 h8 h25 h34 h63 h99 h142)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL329 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h63))
    (fun h28 => ctx.cL8 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem L580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h142 : W142 m) : False :=
  t6756 ctx m h0 h8 h34 h63 h99 h142

theorem t6757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h27 : W27 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => ctx.cL584 (r1010 m) (Seeds.swap_last h27) h157 h131 (Seeds.swap_first h8) h98)
    (fun h99 => Seeds.five40 (r2574 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h185) h99 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140))
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t6758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h27 : W27 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL561 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h159 h120 h131 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h140))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL186 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h61)) h131 (Seeds.swap_last h140))
    (fun h124 => ctx.cL561 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h61)) h131 (Seeds.swap_first h8))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6759 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h27 : W27 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t6757 ctx m h0 h8 h27 h61 h131 h140 h157 h185)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t6758 ctx m h0 h8 h27 h61 h131 h140 h159)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h61 : W61 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL186 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140) (Seeds.swap_last h185))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL561 (r1020 m) h156 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h124 => ctx.cL561 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_first h124) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL584 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h61)) h32)
    (fun h33 => Seeds.five40 (r990 m) (Seeds.swap_last (Seeds.swap_first h0)) h131 h33 (Seeds.swap_first h8) (Seeds.swap_last h185))
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t6762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t6760 ctx m h0 h8 h28 h61 h140 h156 h185)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t6761 ctx m h0 h8 h28 h61 h131 h140 h159 h185)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL584 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185) (Seeds.swap_first h44))
    (fun h45 => Seeds.five40 (r1112 m) (Seeds.swap_last h140) (Seeds.swap_first h8) (Seeds.swap_last h45) h131 (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t6764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h131 : W131 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL561 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) (Seeds.swap_first h8) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL561 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h185) (Seeds.swap_first h8) h131)
    (fun h124 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t6763 ctx m h0 h8 h29 h61 h131 h140 h156 h185)
    (fun h157 => t6764 ctx m h0 h8 h29 h61 h131 h157 h185)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t6759 ctx m h0 h8 h27 h61 h131 h140 h185)
    (fun h28 => t6762 ctx m h0 h8 h28 h61 h131 h140 h185)
    (fun h29 => t6765 ctx m h0 h8 h29 h61 h131 h140 h185)

theorem L674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h61 : W61 m) (h131 : W131 m) (h140 : W140 m) (h185 : W185 m) : False :=
  t6766 ctx m h0 h8 h61 h131 h140 h185

theorem t6767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h66 : W66 m) (h81 : W81 m) : False :=
  branch7 m
    (fun h42 => ctx.cL138 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h0 (Seeds.swap_last h42) h25)
    (fun h43 => ctx.cL387 m h0 h7 h14 h25 h43 h81)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL592 (r246 m) h25 (Seeds.swap_last h0) h66 h47 (Seeds.swap_first h81))

theorem L418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h66 : W66 m) (h81 : W81 m) : False :=
  t6767 ctx m h0 h7 h14 h25 h34 h66 h81

theorem t6768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r254 m) h25 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => ctx.cL548 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_first h123) h158)
    (fun h159 => ctx.cL251 (r420 m) h97 (Seeds.swap_last h25) h42 (Seeds.swap_first h81) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL20 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))

theorem t6769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL543 (r84 m) (Seeds.swap_last h42) h14 h7 h25 (Seeds.swap_last h97) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t6768 ctx m h0 h7 h14 h25 h42 h81 h97 h123 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => ctx.cL465 (r290 m) (Seeds.swap_last h25) h97 h66 h14 (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h67 => t6769 ctx m h0 h7 h14 h25 h42 h67 h81 h97 h123)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => ctx.cL547 (r420 m) h97 (Seeds.swap_last h25) h42 (Seeds.swap_last h7) (Seeds.swap_first h70))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t6771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6770 ctx m h0 h7 h14 h25 h35 h42 h65 h81 h97 h123)
    (fun h82 => ctx.ct5089 m h0 h7 h14 h35 h42 h65 h82 h97 h123)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t6772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => t6771 ctx m h0 h7 h14 h25 h35 h42 h65 h97 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t6773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL138 (r420 m) h97 (Seeds.swap_last h25) (Seeds.swap_first h64) h42 (Seeds.swap_last h0) h14)
    (fun h65 => t6772 ctx m h0 h7 h14 h25 h35 h42 h65 h97)

theorem L576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  t6773 ctx m h0 h7 h14 h25 h35 h42 h97

theorem t6774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six25 (r2238 m) h98 (Seeds.swap_last h43) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h161)) h35 (Seeds.swap_last h14))
    (fun h99 => ctx.cL29 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL408 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h43))
    (fun h157 => Seeds.five34 (r3272 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h14))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit6 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => t6774 ctx m h0 h7 h14 h25 h35 h43 h64 h161)

theorem t6776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) : False :=
  branch23 m
    (fun h138 => ctx.cL136 m h0 h7 h25 h43 h64 h138)
    (fun h139 => ctx.cL687 m h0 h7 h14 h25 h43 h139)
    (fun h140 => t6775 ctx m h0 h7 h14 h25 h35 h43 h64 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) : False :=
  t6776 ctx m h0 h7 h14 h25 h35 h43 h64

theorem t6777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h81 : W81 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL310 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_first h62) (Seeds.swap_first h183) (Seeds.swap_last h14) h0 (Seeds.swap_last h130))
    (fun h184 => ctx.cL573 (r126 m) h7 h25 h140 h184)
    (fun h185 => ctx.cL540 m h0 h7 h14 h25 h42 h185)

theorem t6778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h81 : W81 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => t6777 ctx m h0 h7 h14 h25 h42 h62 h81 h130 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL288 (r62 m) h42 h25 h7 h101 (Seeds.swap_first h82) (Seeds.swap_last h140))
    (fun h141 => Seeds.six11 (r126 m) h141 h130 h101 h7 (Seeds.swap_last h14) h82)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6778 ctx m h0 h7 h14 h25 h42 h62 h81 h130)
    (fun h82 => t6779 ctx m h0 h7 h14 h25 h42 h62 h82 h101 h130)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t6780 ctx m h0 h7 h14 h25 h42 h62 h101 h130)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))
    (fun h65 => Seeds.five37 (r38 m) h25 h7 (Seeds.swap_first h101) h65 (Seeds.swap_first h130))

theorem L709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h101 : W101 m) (h130 : W130 m) : False :=
  t6781 ctx m h0 h7 h14 h25 h42 h101 h130

theorem t6782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL87 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h43 h33)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => L697 ctx m h0 h7 h14 h25 h35 h43 h64)

theorem L670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) : False :=
  t6782 ctx m h0 h7 h14 h25 h43 h64 h82

theorem t6783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL427 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h79) (Seeds.swap_last h35))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h82 => ctx.cL143 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h45 h65 h82)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t6784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h45 : W45 m) (h65 : W65 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => Seeds.five36 (r2942 m) (Seeds.swap_first h65) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h35 => t6783 ctx m h0 h7 h14 h25 h35 h45 h65 h123 h130)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L377 ctx, L327 ctx, L614 ctx, L421 ctx, L429 ctx, L403 ctx, L644 ctx, L580 ctx, L674 ctx, L418 ctx, L576 ctx, L697 ctx, L709 ctx, L670 ctx, t6784 ctx⟩

end SevenDirections.Checked.B85
