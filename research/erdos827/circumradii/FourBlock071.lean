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
import FourLabels19
import FourLabels20
import FourLabels21
import FourLabels22
import FourLabels23
import FourLabels24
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
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 72. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B71

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL132 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W138 m → W157 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL217 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W80 m → W143 m → False
  cL224 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W80 m → False
  cL273 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W80 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL153 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W66 m → W82 m → W96 m → False
  cL171 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → W161 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL200 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W65 m → W120 m → False
  cL95 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W127 m → W138 m → W182 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL551 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W101 m → W138 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL336 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W70 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL454 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W182 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  ct5616 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W31 m → W61 m → W160 m → False
  ct5619 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W61 m → W97 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL354 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W98 m → W120 m → False
  ct5629 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W124 m → W126 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL698 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W35 m → W126 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL357 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W122 m → W160 m → False
  cL676 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W181 m → False
  ct5699 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W63 m → W81 m → W98 m → W121 m → W130 m → W160 m → False

theorem t5620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => ctx.cL11 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h66)) h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL6 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7 h16)
    (fun h124 => Seeds.unit111 (r2143 m) (Seeds.swap_last (Seeds.swap_first h66)) h61 (Seeds.swap_first h101) h124 (Seeds.swap_last (Seeds.swap_first h16)) h27)
    (fun h125 => ctx.cL276 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit107 (r2090 m) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h7)) h180 (Seeds.swap_last h16))
    (fun h181 => ctx.cL20 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66))
    (fun h182 => t5620 ctx m h0 h7 h16 h27 h61 h66 h101 h160 h182)
    (fun h183 => Seeds.six49 (r872 m) (Seeds.swap_last h101) (Seeds.swap_first h66) (Seeds.swap_last h16) (Seeds.swap_last h27) h183 (Seeds.swap_first h7))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h101 : W101 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => t5621 ctx m h0 h7 h16 h27 h32 h61 h66 h101 h160)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL143 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_last h16) h69 h27 h101)
    (fun h70 => ctx.cL342 (r4038 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.ct5619 m h0 h7 h16 h27 h32 h61 h97 h160)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL431 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h160) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t5622 ctx m h0 h7 h16 h27 h32 h61 h101 h160)

theorem t5624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct5616 m h0 h7 h16 h27 h31 h61 h160)
    (fun h32 => t5623 ctx m h0 h7 h16 h27 h32 h61 h160)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem L714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h160 : W160 m) : False :=
  t5624 ctx m h0 h7 h16 h27 h61 h160

theorem t5625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h79 : W79 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.five21 (r1212 m) h16 h7 h27 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h180))
    (fun h181 => Seeds.five36 (r534 m) (Seeds.swap_last h31) (Seeds.swap_last h79) (Seeds.swap_first h27) (Seeds.swap_last h181) (Seeds.swap_first h120))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL296 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h131 h7 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL347 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h120 (Seeds.swap_last h185) h7)

theorem t5626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h98 : W98 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5625 ctx m h0 h7 h16 h27 h31 h79 h98 h120 h131)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL333 (r722 m) (Seeds.swap_first h0) h16 h131 h81 h98)
    (fun h82 => Seeds.five40 (r296 m) h98 (Seeds.swap_first h27) (Seeds.swap_last h31) h82 (Seeds.swap_first h120))
    (fun h83 => ctx.cL342 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_first h16) (Seeds.swap_last h7))

theorem t5627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL224 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h31) h120 h130 h7 h16)
    (fun h131 => t5626 ctx m h0 h7 h16 h27 h31 h98 h120 h131)

theorem t5628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5627 ctx m h0 h7 h16 h27 h31 h98 h120)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL121 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h98)

theorem L354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h98 : W98 m) (h120 : W120 m) : False :=
  t5628 ctx m h0 h7 h16 h27 h98 h120

theorem t5629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL70 (r1598 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last h27))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL282 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_first h27) (Seeds.swap_first h126) (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h70 => ctx.cL105 m h0 h7 h16 h61 h70 h124 h126)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h126 : W126 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL211 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) h31 h159 h124 (Seeds.swap_last h69))
    (fun h32 => ctx.cL134 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h16 h126 h65)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL95 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_first h126) h69 (Seeds.swap_last h35))

theorem t5631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL70 (r1598 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last h27))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t5630 ctx m h0 h7 h16 h27 h65 h69 h124 h126 h159)
    (fun h70 => ctx.cL65 m h0 h7 h27 h65 h70 h126)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h124 : W124 m) (h126 : W126 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5629 ctx m h0 h7 h16 h27 h61 h124 h126)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.five13 (r3326 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h65 => t5631 ctx m h0 h7 h16 h27 h65 h124 h126 h159)

theorem t5633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h126 : W126 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL565 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) h159 (Seeds.swap_last (Seeds.swap_first h0)) h126 h7)
    (fun h123 => ctx.cL6 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7 h16)
    (fun h124 => t5632 ctx m h0 h7 h16 h27 h124 h126 h159)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem L585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h126 : W126 m) (h159 : W159 m) : False :=
  t5633 ctx m h0 h7 h16 h27 h126 h159

theorem t5634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h96 : W96 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL243 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_first h181) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h182 => ctx.cL103 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) h129 (Seeds.swap_last h16))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL591 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h129) h35)
    (fun h185 => Seeds.unit72 (r4296 m) (Seeds.swap_last h42) (Seeds.swap_first h124) (Seeds.swap_last h7) (Seeds.swap_first h185) (Seeds.swap_first h16))

theorem t5635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h96 : W96 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => ctx.cL122 m h0 h7 h16 h28 h35 h65 h126)
    (fun h127 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t5634 ctx m h0 h7 h16 h28 h35 h42 h65 h96 h124 h129)
    (fun h130 => ctx.cL360 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t5636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h96 : W96 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL123 (r1020 m) h156 (Seeds.swap_last h28) h120 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65)
    (fun h121 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t5635 ctx m h0 h7 h16 h28 h35 h42 h65 h96 h124 h156)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h96 : W96 m) : False :=
  branch26 m
    (fun h156 => t5636 ctx m h0 h7 h16 h28 h35 h42 h65 h96 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h159 => ctx.cL4 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h159) (Seeds.swap_last h42) h7)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL329 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h42))

theorem t5638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h81 : W81 m) (h97 : W97 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h67 => ctx.cL98 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) h67 (Seeds.swap_first h28) (Seeds.swap_last h97))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL6 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h81) (Seeds.swap_first h69) (Seeds.swap_last h0))
    (fun h70 => ctx.cL70 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_last h7) (Seeds.swap_first h70) h143)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL138 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h139) h28 (Seeds.swap_last h120))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => t5638 ctx m h0 h7 h16 h28 h42 h81 h97 h143)

theorem t5640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => ctx.cL273 m h0 h7 h16 h28 h35 h65 h80)
    (fun h81 => t5639 ctx m h0 h7 h16 h28 h35 h42 h81 h97 h120)
    (fun h82 => Seeds.unit111 (r2817 m) (Seeds.swap_last h65) (Seeds.swap_first h97) (Seeds.swap_last h82) (Seeds.swap_last h35) (Seeds.swap_first h120) (Seeds.swap_first h42))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t5641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.six14 (r3326 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h97) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t5642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) : False :=
  branch20 m
    (fun h120 => t5640 ctx m h0 h7 h16 h28 h35 h42 h65 h97 h120)
    (fun h121 => Seeds.unit66 (r1519 m) (Seeds.swap_first h121) (Seeds.swap_last h42) (Seeds.swap_last h97) (Seeds.swap_last h65))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t5641 ctx m h0 h7 h16 h28 h42 h97 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL704 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h121 => ctx.cL80 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL122 m h0 h7 h16 h28 h35 h65 h126)
    (fun h127 => ctx.cL186 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last h65))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL93 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h28) (Seeds.swap_last h0) h65)
    (fun h130 => ctx.cL187 m h0 h7 h16 h28 h65 h120 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t5645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => ctx.cL122 m h0 h7 h16 h28 h35 h65 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL93 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h28) (Seeds.swap_last h0) h65)
    (fun h130 => ctx.cL200 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h130 (Seeds.swap_last h35) (Seeds.swap_first h7) (Seeds.swap_last h65))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t5646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h98 : W98 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => t5644 ctx m h0 h7 h16 h28 h35 h65 h98 h120)
    (fun h121 => t5645 ctx m h0 h7 h16 h28 h35 h65 h98 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t5643 ctx m h0 h7 h16 h28 h35 h65 h98 h141)
    (fun h142 => ctx.cL12 m h0 h7 h42 h142)
    (fun h143 => t5646 ctx m h0 h7 h16 h28 h35 h42 h65 h98 h143)

theorem t5648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) : False :=
  branch16 m
    (fun h96 => t5637 ctx m h0 h7 h16 h28 h35 h42 h65 h96)
    (fun h97 => t5642 ctx m h0 h7 h16 h28 h35 h42 h65 h97)
    (fun h98 => t5647 ctx m h0 h7 h16 h28 h35 h42 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t5649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h96 : W96 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.five36 (r2238 m) h35 h65 (Seeds.swap_first h158) h81 (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL187 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h43)) h96)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)

theorem t5650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h96 : W96 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r55 m) (Seeds.swap_first h69) h138 (Seeds.swap_last h158) h35)
    (fun h139 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL69 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h28)))

theorem t5651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h96 : W96 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => ctx.cL189 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h43))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t5650 ctx m h0 h7 h16 h28 h35 h43 h65 h69 h82 h96 h124 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h96 : W96 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL153 m h0 h7 h16 h28 h66 h82 h96)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t5651 ctx m h0 h7 h16 h28 h35 h43 h65 h69 h82 h96 h158)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL273 m h0 h7 h16 h28 h35 h65 h80)
    (fun h81 => t5649 ctx m h0 h7 h16 h35 h43 h65 h81 h96 h158)
    (fun h82 => t5652 ctx m h0 h7 h16 h28 h35 h43 h65 h82 h96 h158)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t5654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL243 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_first h181) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h182 => Seeds.five21 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r902 m) h138 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL333 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h43) h120 h65)
    (fun h121 => t5654 ctx m h0 h7 h16 h65 h96 h121 h138 h161)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL273 m h0 h7 h16 h28 h35 h65 h80)
    (fun h81 => ctx.cL187 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h43)) h96)
    (fun h82 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t5657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t5655 ctx m h0 h7 h16 h28 h35 h43 h65 h96 h138 h161)
    (fun h139 => t5656 ctx m h0 h7 h16 h28 h35 h43 h65 h96 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t5658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h96 : W96 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r434 m) (Seeds.swap_last h43) h96 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t5653 ctx m h0 h7 h16 h28 h35 h43 h65 h96 h158)
    (fun h159 => ctx.cL14 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t5657 ctx m h0 h7 h16 h28 h35 h43 h65 h96 h161)

theorem t5659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL333 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h43) h120 h65)
    (fun h121 => Seeds.five13 (r2318 m) (Seeds.swap_first h121) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h98) (Seeds.swap_first h43))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL219 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h16) h161)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t5660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t5659 ctx m h0 h7 h16 h28 h35 h43 h65 h98 h138 h161)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t5661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => ctx.cL584 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h65) (Seeds.swap_first h16) h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL14 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t5660 ctx m h0 h7 h16 h28 h35 h43 h65 h98 h161)

theorem t5662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) : False :=
  branch16 m
    (fun h96 => t5658 ctx m h0 h7 h16 h28 h35 h43 h65 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t5661 ctx m h0 h7 h16 h28 h35 h43 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t5663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) : False :=
  branch7 m
    (fun h42 => t5648 ctx m h0 h7 h16 h28 h35 h42 h65)
    (fun h43 => t5662 ctx m h0 h7 h16 h28 h35 h43 h65)
    (fun h44 => ctx.cL246 m h0 h7 h28 h35 h44 h65)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) : False :=
  t5663 ctx m h0 h7 h16 h28 h35 h65

theorem t5664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => ctx.cL195 (r390 m) h62 (Seeds.swap_last h7) h47 (Seeds.swap_first h122) (Seeds.swap_first h126))
    (fun h63 => ctx.cL142 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h29) h63)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h122 : W122 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL329 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h29))
    (fun h43 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))
    (fun h44 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))
    (fun h45 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t5664 ctx m h0 h7 h16 h29 h35 h47 h122 h126)

theorem t5666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h122 : W122 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL235 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) h126 (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t5665 ctx m h0 h7 h16 h29 h35 h122 h126 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t5667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h122 : W122 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t5666 ctx m h0 h7 h16 h29 h35 h122 h126 h141)
    (fun h142 => ctx.cL573 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h29) (Seeds.swap_first h35))
    (fun h143 => Seeds.unit60 (r2113 m) (Seeds.swap_last h143) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t5668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL336 (r992 m) h121 h126 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last h35) (Seeds.swap_first h7))
    (fun h122 => t5667 ctx m h0 h7 h16 h29 h35 h122 h126)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.five7 (r3048 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h124) (Seeds.swap_last h35) h126 h16)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h126 : W126 m) : False :=
  t5668 ctx m h0 h7 h16 h29 h35 h126

theorem t5669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h42 : W42 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => L672 ctx (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h31 h7 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h141))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL92 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h33) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) h121)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL342 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last h35) (Seeds.swap_first h42))

theorem t5670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h42 : W42 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5669 ctx m h0 h7 h16 h29 h42 h98 h121 h141)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL200 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h100) (Seeds.swap_first h29) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h101 => ctx.cL93 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h101) (Seeds.swap_last h7) (Seeds.swap_first h42) (Seeds.swap_first h141))

theorem t5671 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => L672 ctx (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h29)) h7 h31)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL80 (r1202 m) h16 (Seeds.swap_last h45) h31 (Seeds.swap_first h160) h7 h63)
    (fun h161 => ctx.cL673 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h79)) h31)

theorem t5672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h63 : W63 m) (h79 : W79 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h183 => Seeds.five37 (r3176 m) (Seeds.swap_first h183) (Seeds.swap_first h79) (Seeds.swap_last h158) (Seeds.swap_last h100) (Seeds.swap_first h0))
    (fun h184 => ctx.cL342 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h184) (Seeds.swap_first h141))
    (fun h185 => ctx.cL329 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t5673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h32 : W32 m) (h45 : W45 m) (h63 : W63 m) (h79 : W79 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t5672 ctx m h0 h29 h63 h79 h100 h121 h141 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL20 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h32))

theorem t5674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h32 : W32 m) (h45 : W45 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => ctx.cL448 (r440 m) (Seeds.swap_last h79) h96 (Seeds.swap_first h45) h63 h0)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t5673 ctx m h0 h29 h32 h45 h63 h79 h100 h121 h141)
    (fun h101 => ctx.cL551 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_first h45) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h32))

theorem t5675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5671 ctx m h7 h16 h29 h31 h45 h63 h79 h121 h141)
    (fun h32 => t5674 ctx m h0 h29 h32 h45 h63 h79 h121 h141)
    (fun h33 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t5676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h96 : W96 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL142 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h29) h63)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => ctx.cL551 (r2522 m) h29 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h63)) h158 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h131 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t5677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t5676 ctx m h0 h16 h29 h35 h47 h63 h79 h96 h121 h141 h158)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL331 (r3084 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h63)) h16 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => t5677 ctx m h0 h16 h29 h35 h47 h63 h79 h121 h141 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_first h47))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r2174 m) (Seeds.swap_first h31) h29 (Seeds.swap_first h47))
    (fun h32 => ctx.cL20 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) h29)
    (fun h33 => ctx.cL12 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_first h33) (Seeds.swap_last h47))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t5678 ctx m h0 h16 h29 h35 h47 h63 h79 h121 h141)

theorem t5680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t5670 ctx m h0 h7 h16 h29 h42 h79 h121 h141)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => t5675 ctx m h0 h7 h16 h29 h45 h63 h79 h121 h141)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t5679 ctx m h0 h16 h29 h47 h63 h79 h121 h141)

theorem t5681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => L672 ctx (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h29)) h7 h31)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL107 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h45 h160)
    (fun h161 => ctx.cL673 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h79)) h31)

theorem t5682 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL11 (r1016 m) (Seeds.swap_last h121) h158 (Seeds.swap_first h32) h182)
    (fun h183 => ctx.cL217 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h184 => ctx.cL342 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h184) (Seeds.swap_first h141))
    (fun h185 => Seeds.unit111 (r4276 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h7))

theorem t5683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t5682 ctx m h7 h16 h29 h32 h45 h64 h79 h96 h121 h141 h158)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL126 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h45) h29 (Seeds.swap_first h64) h7)
    (fun h101 => Seeds.six10 (r3374 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7) h101 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t5684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t5683 ctx m h0 h7 h16 h29 h32 h45 h64 h79 h121 h141 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL107 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h45 h160)
    (fun h161 => ctx.cL20 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h32))

theorem t5685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5681 ctx m h0 h7 h29 h31 h45 h64 h79 h121 h141)
    (fun h32 => t5684 ctx m h0 h7 h16 h29 h32 h45 h64 h79 h121 h141)
    (fun h33 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t5686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL132 (r3084 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h47) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h121) h16 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL650 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h47))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5686 ctx m h0 h16 h29 h47 h64 h98 h121 h141)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL396 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h64) h47 h0 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => t5687 ctx m h0 h7 h16 h29 h47 h64 h79 h121 h130 h141)
    (fun h131 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t5689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t5670 ctx m h0 h7 h16 h29 h42 h79 h121 h141)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => t5685 ctx m h0 h7 h16 h29 h45 h64 h79 h121 h141)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t5688 ctx m h0 h7 h16 h29 h47 h64 h79 h121 h141)

theorem t5690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL306 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) h79 h16 (Seeds.swap_first h141))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t5680 ctx m h0 h7 h16 h29 h63 h79 h121 h141)
    (fun h64 => t5689 ctx m h0 h7 h16 h29 h64 h79 h121 h141)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => t5690 ctx m h0 h7 h16 h29 h79 h121 h141)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h79 : W79 m) (h141 : W141 m) : False :=
  t5691 ctx m h0 h7 h16 h29 h79 h141

theorem t5692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h122 : W122 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit52 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h62 => ctx.cL454 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h7) h16)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h122 : W122 m) (h160 : W160 m) : False :=
  t5692 ctx m h0 h7 h16 h29 h122 h160

theorem t5693 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h62 : W62 m) (h101 : W101 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r398 m) h62 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL143 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_last h16) h69 h27 h101)
    (fun h70 => Seeds.unit6 (r1874 m) (Seeds.swap_last h181) h70 h101)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL597 (r26 m) (Seeds.swap_last h0) h31 h16 h99 h181)
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t5693 ctx m h0 h7 h16 h27 h31 h62 h101 h181)

theorem t5695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit0 (r360 m) h26 h62)
    (fun h27 => t5694 ctx m h0 h7 h16 h27 h31 h62 h80 h181)
    (fun h28 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h29 => ctx.cL29 (r902 m) h138 h122 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h181) (Seeds.swap_first h62))

theorem t5696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => t5695 ctx m h0 h7 h16 h31 h62 h80 h122 h138 h181)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL157 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h143) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h31)))

theorem t5697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => t5696 ctx m h0 h7 h16 h31 h62 h80 h122 h181)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t5698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h62 : W62 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => t5697 ctx m h0 h7 h16 h31 h62 h80 h181)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.five7 (r842 m) (Seeds.swap_first h0) (Seeds.swap_last h16) h62 h82 h181)
    (fun h83 => Seeds.five0 (r1128 m) (Seeds.swap_last (Seeds.swap_first h0)) h16 (Seeds.swap_last (Seeds.swap_first h62)) h83)

theorem L676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h62 : W62 m) (h181 : W181 m) : False :=
  t5698 ctx m h0 h7 h16 h31 h62 h181

theorem t5699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL171 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h31 h7 (Seeds.swap_first h160) (Seeds.swap_last h98) h63)
    (fun h43 => ctx.cL8 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL143 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_first h31) (Seeds.swap_first h7) (Seeds.swap_last h47))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L714 ctx, L354 ctx, t5629 ctx, L585 ctx, L672 ctx, L698 ctx, L617 ctx, L357 ctx, L676 ctx, t5699 ctx⟩

end SevenDirections.Checked.B71
