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

/-! Conditional deductions for the seven-point chord proof, block 81. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B80

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL27 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W161 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL162 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W80 m → W138 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL33 : ∀ m : Model G, W0 m → W7 m → W32 m → W125 m → W140 m → W180 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL217 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W80 m → W143 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL518 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W142 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL416 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → W183 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL676 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W181 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  cL519 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W83 m → W126 m → False
  cL713 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W125 m → W161 m → False
  cL328 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → W138 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL449 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W96 m → W141 m → False
  cL610 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W143 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL411 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W71 m → W182 m → False
  cL679 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W158 m → W182 m → False
  cL535 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W100 m → W185 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL606 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W161 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  ct6326 : ∀ m : Model G, W0 m → W7 m → W28 m → W31 m → W68 m → W100 m → W128 m → W156 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL684 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W128 m → W156 m → False
  cL553 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W125 m → W180 m → False
  cL608 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W180 m → False
  cL383 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W97 m → W130 m → False
  cL489 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W185 m → False
  cL549 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W81 m → W185 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL479 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W120 m → W181 m → False
  cL620 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W100 m → W120 m → False
  cL545 : ∀ m : Model G, W0 m → W7 m → W29 m → W100 m → W120 m → W128 m → False
  cL666 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W138 m → W161 m → False
  cL314 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W99 m → W120 m → False
  ct6400 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W122 m → W127 m → W143 m → False
  ct6404 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W124 m → W127 m → W143 m → W182 m → False

theorem t6327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => ctx.ct6326 m h0 h7 h28 h31 h68 h100 h128 h156)
    (fun h69 => ctx.cL342 (r1046 m) (Seeds.swap_last h156) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t6328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6327 ctx m h0 h7 h28 h31 h100 h128 h156)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  t6328 ctx m h0 h7 h28 h100 h128 h156

theorem t6329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL331 (r126 m) h7 h0 h101 (Seeds.swap_first h126) h180)
    (fun h127 => ctx.cL451 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h101) h127)
    (fun h128 => Seeds.unit60 (r2065 m) h128 h28 (Seeds.swap_first h101))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL238 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h61) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h131 => ctx.cL365 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t6330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL152 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h101) (Seeds.swap_first h31))
    (fun h32 => ctx.cL6 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28 h7)
    (fun h33 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h34 => t6329 ctx m h0 h7 h28 h34 h61 h101 h125 h180)
    (fun h35 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t6331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h101 : W101 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6330 ctx m h0 h7 h28 h61 h101 h125 h180)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h101 : W101 m) (h125 : W125 m) (h180 : W180 m) : False :=
  t6331 ctx m h0 h7 h28 h101 h125 h180

theorem t6332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.six66 (r1448 m) (Seeds.swap_last (Seeds.swap_first h66)) h180 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_first h15) h34)
    (fun h67 => ctx.cL14 (r2000 m) (Seeds.swap_last h142) (Seeds.swap_last h180) (Seeds.swap_first h79) (Seeds.swap_first h67))
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL33 (r722 m) (Seeds.swap_first h0) h15 h28 h71 h79 (Seeds.swap_last h180))

theorem t6333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h131 : W131 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five21 (r1094 m) h28 h31 h15 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h180))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => t6332 ctx m h0 h15 h28 h34 h79 h120 h131 h142 h180)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t6334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL452 (r1634 m) (Seeds.swap_last (Seeds.swap_first h15)) h142 h127 (Seeds.swap_first h7) h79 (Seeds.swap_last h180))
    (fun h128 => ctx.cL56 m h0 h7 h28 h79 h128 h180)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => t6333 ctx m h0 h7 h15 h28 h79 h120 h131 h142 h180)

theorem t6335 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h83 : W83 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit111 (r3545 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h28)) h180 (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => Seeds.five21 (r1754 m) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h15)) h35 (Seeds.swap_last (Seeds.swap_first h28)))

theorem t6336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6334 ctx m h0 h7 h15 h28 h79 h120 h142 h180)
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t6335 ctx m h0 h7 h15 h28 h44 h83 h142 h180)

theorem t6337 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h120 : W120 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2000 m) (Seeds.swap_last h142) (Seeds.swap_last h180) (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => Seeds.five34 (r782 m) h28 h16 (Seeds.swap_first h159) (Seeds.swap_first h142) (Seeds.swap_first h180))
    (fun h160 => ctx.cL14 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h160 h142)
    (fun h161 => ctx.cL448 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h7 h16)

theorem t6338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t6336 ctx m h0 h7 h15 h28 h44 h120 h142 h180)
    (fun h16 => t6337 ctx m h7 h16 h28 h120 h142 h180)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t6339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t6338 ctx m h0 h7 h28 h44 h120 h142 h180)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL14 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h142))
    (fun h47 => ctx.cL14 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))

theorem L608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h120 : W120 m) (h142 : W142 m) (h180 : W180 m) : False :=
  t6339 ctx m h0 h7 h28 h120 h142 h180

theorem t6340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h83 : W83 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL511 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_last h97) h29)
    (fun h67 => ctx.cL84 m h0 h7 h14 h29 h34 h67 h130)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit73 (r3400 m) h83 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t6341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t6340 ctx m h0 h7 h14 h29 h34 h83 h97 h130)

theorem t6342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6341 ctx m h0 h7 h14 h29 h34 h45 h97 h130)
    (fun h15 => ctx.cL157 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h45) (Seeds.swap_last h7) h15 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t6343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => t6342 ctx m h0 h7 h29 h34 h45 h97 h130)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem L383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h97 : W97 m) (h130 : W130 m) : False :=
  t6343 ctx m h0 h7 h29 h34 h97 h130

theorem t6344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h79 : W79 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL143 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) (Seeds.swap_last h185) (Seeds.swap_last h34) h66)
    (fun h67 => ctx.cL20 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL704 m h0 h7 h34 h69 h185)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL637 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t6345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6344 ctx m h0 h7 h14 h29 h34 h79 h120 h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h61 : W61 m) (h79 : W79 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL143 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) (Seeds.swap_last h185) (Seeds.swap_last h34) h66)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL704 m h0 h7 h34 h69 h185)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL162 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) h120 (Seeds.swap_last h185) h71 (Seeds.swap_first h79))

theorem t6347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h61 : W61 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6346 ctx m h0 h7 h29 h34 h61 h79 h120 h185)
    (fun h80 => ctx.cL20 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h79 : W79 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL143 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h120) (Seeds.swap_last h185) (Seeds.swap_last h34) h66)
    (fun h67 => ctx.cL20 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL704 m h0 h7 h34 h69 h185)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL333 (r4010 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h79) (Seeds.swap_first h120) h29)

theorem t6349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h80 : W80 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit61 (r659 m) (Seeds.swap_first h15) h80 (Seeds.swap_last h7) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => ctx.cL610 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h141 h80 h34 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h142 => ctx.cL217 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h142 (Seeds.swap_last (Seeds.swap_first h120)) h63 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6348 ctx m h0 h7 h29 h34 h79 h120 h185)
    (fun h80 => t6349 ctx m h0 h7 h15 h29 h34 h63 h80 h120 h185)
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6347 ctx m h0 h7 h29 h34 h61 h120 h185)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t6350 ctx m h0 h7 h15 h29 h34 h63 h120 h185)
    (fun h64 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6345 ctx m h0 h7 h14 h29 h34 h120 h185)
    (fun h15 => t6351 ctx m h0 h7 h15 h29 h34 h120 h185)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL659 (r126 m) h7 h0 h17 h34 h185)

theorem L489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h120 : W120 m) (h185 : W185 m) : False :=
  t6352 ctx m h0 h7 h29 h34 h120 h185

theorem t6353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL249 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) (Seeds.swap_first h157) (Seeds.swap_last h185) (Seeds.swap_last h44) (Seeds.swap_first h81))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t6354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h61 : W61 m) (h81 : W81 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL584 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185) (Seeds.swap_first h44))
    (fun h157 => t6353 ctx m h0 h29 h44 h61 h81 h157 h185)
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_last h160) (Seeds.swap_last h44))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h81 : W81 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6354 ctx m h0 h7 h29 h44 h61 h81 h185)
    (fun h62 => ctx.cL518 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h185)
    (fun h63 => ctx.cL219 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h0 h185 (Seeds.swap_last h44))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h81 : W81 m) (h185 : W185 m) : False :=
  t6355 ctx m h0 h7 h29 h44 h81 h185

theorem t6356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL27 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_first h29) h0 h156)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL679 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_first h31) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6356 ctx m h0 h7 h15 h29 h31 h44 h101 h156)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))
    (fun h35 => ctx.cL15 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29) h7)

theorem t6358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch26 m
    (fun h156 => t6357 ctx m h0 h7 h15 h29 h44 h101 h156)
    (fun h157 => ctx.cL411 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last h101) (Seeds.swap_last h44) (Seeds.swap_last h7) h15)
    (fun h158 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_last h160) (Seeds.swap_last h44))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => ctx.cL27 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_first h29) h0 h156)
    (fun h157 => ctx.cL606 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h120))
    (fun h158 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_last h160) (Seeds.swap_last h44))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL676 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h31) (Seeds.swap_first h101) (Seeds.swap_first h142) (Seeds.swap_last h120))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t6359 ctx m h0 h7 h29 h33 h44 h79 h101 h120 h142)
    (fun h34 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))
    (fun h35 => ctx.cL15 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29) h7)

theorem t6361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h44 : W44 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6360 ctx m h0 h7 h16 h29 h44 h79 h101 h120 h142)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL29 m h0 h7 h16 h81 h120 h142)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t6358 ctx m h0 h7 h15 h29 h44 h101 h120)
    (fun h16 => t6361 ctx m h0 h7 h16 h29 h44 h101 h120 h142)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t6363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h101 : W101 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t6362 ctx m h0 h7 h29 h44 h101 h120 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h101 : W101 m) (h120 : W120 m) : False :=
  t6363 ctx m h0 h7 h29 h44 h101 h120

theorem t6364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL309 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h120 : W120 m) (h181 : W181 m) : False :=
  t6364 ctx m h0 h7 h29 h44 h120 h181

theorem t6365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six66 (r852 m) h120 (Seeds.swap_last h157) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7) (Seeds.swap_first h0) h61)
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => L608 ctx (r126 m) h7 h0 h63 (Seeds.swap_last (Seeds.swap_first h120)) h128 h157)
    (fun h64 => ctx.cL416 (r534 m) (Seeds.swap_last h68) (Seeds.swap_last h31) (Seeds.swap_first h100) (Seeds.swap_last h42) h64 (Seeds.swap_first h120))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch26 m
    (fun h156 => ctx.cL4 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) (Seeds.swap_last h100) (Seeds.swap_first h42) h15)
    (fun h157 => t6365 ctx m h0 h7 h29 h31 h42 h68 h100 h120 h128 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL297 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h120) (Seeds.swap_last h7) (Seeds.swap_first h31) (Seeds.swap_last h128))

theorem t6367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch7 m
    (fun h42 => t6366 ctx m h0 h7 h15 h29 h31 h42 h68 h100 h120 h128)
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL484 m h0 h7 h29 h44 h68)
    (fun h45 => ctx.cL163 (r3656 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h0) h29)
    (fun h46 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t6368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.five0 (r1280 m) (Seeds.swap_last h120) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68))
    (fun h183 => ctx.cL365 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) h7 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL36 (r870 m) h120 (Seeds.swap_first h0) h185 h68)

theorem t6369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL328 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h7 (Seeds.swap_last h68) (Seeds.swap_first h61))
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h64 => t6368 ctx m h0 h7 h15 h33 h64 h68 h100 h120 h128)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6367 ctx m h0 h7 h15 h29 h31 h68 h100 h120 h128)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t6369 ctx m h0 h7 h15 h29 h33 h68 h100 h120 h128)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t6371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h81 : W81 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit100 (r2517 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h29) (Seeds.swap_last h17))
    (fun h157 => Seeds.unit66 (r25 m) h81 h157 (Seeds.swap_last h128) h17)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL297 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h120) (Seeds.swap_last h7) (Seeds.swap_first h31) (Seeds.swap_last h128))

theorem t6372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL676 (r3630 m) (Seeds.swap_first h68) (Seeds.swap_first h17) (Seeds.swap_last h79) (Seeds.swap_first h100) (Seeds.swap_first h128) (Seeds.swap_first h120))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => t6371 ctx m h0 h7 h17 h29 h31 h68 h81 h100 h120 h128)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))

theorem t6373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6372 ctx m h0 h7 h17 h29 h31 h68 h100 h120 h128)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => ctx.cL422 (r126 m) h7 h0 h17 h68 h33 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t6374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t6370 ctx m h0 h7 h15 h29 h68 h100 h120 h128)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => t6373 ctx m h0 h7 h17 h29 h68 h100 h120 h128)

theorem t6375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t6374 ctx m h0 h7 h29 h68 h100 h120 h128)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) : False :=
  t6375 ctx m h0 h7 h29 h68 h100 h120

theorem t6376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h64 : W64 m) (h69 : W69 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit6 (r1238 m) h128 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => ctx.cL160 (r126 m) h7 h0 h69 h128 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL20 (r872 m) h120 h128 h185)

theorem t6377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h69 : W69 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL519 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h7))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t6376 ctx m h0 h7 h64 h69 h100 h120 h128)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => L620 ctx m h0 h7 h29 h68 h100 h120)
    (fun h69 => t6377 ctx m h0 h7 h29 h69 h100 h120 h128)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem L545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) : False :=
  t6378 ctx m h0 h7 h29 h100 h120 h128

theorem t6379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r992 m) h127 h138 (Seeds.swap_first h180))
    (fun h181 => ctx.cL422 (r902 m) h138 h122 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h181))
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => ctx.cL20 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h183))
    (fun h184 => ctx.cL344 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => t6379 ctx m h0 h7 h29 h122 h127 h138 h161)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL329 (r1622 m) (Seeds.swap_first h138) h124 h127 h161)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) : False :=
  t6380 ctx m h0 h7 h29 h127 h138 h161

theorem t6381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL319 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h80 (Seeds.swap_first h99))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL70 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h80))
    (fun h64 => ctx.cL277 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 h99 (Seeds.swap_last h64) h120 h80)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t6382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL449 (r252 m) h31 (Seeds.swap_last h0) h66 h99 h80 h120)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL20 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) h15)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t6381 ctx m h0 h7 h15 h31 h71 h80 h99 h120 h130)

theorem t6383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h69 : W69 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => ctx.cL604 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_last h47) h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h99))
    (fun h157 => ctx.cL98 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h31) (Seeds.swap_last h157) (Seeds.swap_first h7) h120)
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL70 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_last h16) h160 h69)
    (fun h161 => ctx.cL20 (r1592 m) (Seeds.swap_first h120) h130 h161)

theorem t6384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h47 : W47 m) (h69 : W69 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL535 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h99) h26)
    (fun h27 => ctx.cL637 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h130 h99)
    (fun h28 => t6383 ctx m h0 h7 h16 h28 h31 h47 h69 h99 h120 h130)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t6385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h69 : W69 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => ctx.cL160 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_first h80) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit6 (r2522 m) h99 (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL20 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t6384 ctx m h0 h7 h16 h31 h47 h69 h99 h120 h130)

theorem t6386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL449 (r252 m) h31 (Seeds.swap_last h0) h66 h99 h80 h120)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => t6385 ctx m h0 h7 h16 h31 h69 h80 h99 h120 h130)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t6387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t6382 ctx m h0 h7 h15 h31 h80 h99 h120 h130)
    (fun h16 => t6386 ctx m h0 h7 h16 h31 h80 h99 h120 h130)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t6388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h70 : W70 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.five21 (r3324 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h131) (Seeds.swap_last h0))
    (fun h140 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => Seeds.five40 (r86 m) h31 h15 (Seeds.swap_last h0) (Seeds.swap_first h99) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL342 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h120))

theorem t6389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h63 : W63 m) (h70 : W70 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t6388 ctx m h0 h7 h15 h31 h70 h80 h99 h120 h131)
    (fun h16 => ctx.cL448 (r170 m) (Seeds.swap_last h7) h80 h63 h16 h31)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t6390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h70 : W70 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1383 m) h131 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t6389 ctx m h0 h7 h31 h63 h70 h80 h99 h120 h131)
    (fun h64 => ctx.cL20 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t6391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => ctx.cL449 (r252 m) h31 (Seeds.swap_last h0) h66 h99 h80 h120)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL152 (r2472 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h131) (Seeds.swap_last h0) (Seeds.swap_last h99) (Seeds.swap_first h80))
    (fun h70 => t6390 ctx m h0 h7 h31 h70 h80 h99 h120 h131)
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t6392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t6387 ctx m h0 h7 h31 h80 h99 h120 h130)
    (fun h131 => t6391 ctx m h0 h7 h31 h80 h99 h120 h131)

theorem L314 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h99 : W99 m) (h120 : W120 m) : False :=
  t6392 ctx m h0 h7 h31 h80 h99 h120

theorem t6393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL498 (r1040 m) (Seeds.swap_last h127) h158 (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h143) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cK55 (r3638 m) (Seeds.swap_first h80) (Seeds.swap_first h70) (Seeds.swap_first h101) (Seeds.swap_last h180) h62)
    (fun h71 => ctx.cL331 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 (Seeds.swap_last h122) h80 h7)

theorem t6394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL94 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h100 => Seeds.unit6 (r1250 m) h158 h27 (Seeds.swap_first h100))
    (fun h101 => t6393 ctx m h0 h7 h31 h62 h80 h101 h122 h127 h143 h158 h180)

theorem t6395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => t6394 ctx m h0 h7 h27 h31 h62 h80 h122 h127 h143 h158 h180)
    (fun h181 => ctx.cL713 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h182 => ctx.cL573 (r390 m) h62 h0 (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h183 => Seeds.five24 (r750 m) (Seeds.swap_last (Seeds.swap_first h0)) h127 h143 (Seeds.swap_last h80) h183)
    (fun h184 => ctx.cL573 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL540 (r168 m) (Seeds.swap_last h7) h62 h80 h0 h66 (Seeds.swap_last h160))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL391 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h143))
    (fun h70 => ctx.cL639 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_first h31) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL331 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 (Seeds.swap_last h122) h80 h7)

theorem t6397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t6395 ctx m h0 h7 h27 h31 h62 h80 h122 h127 h143 h158)
    (fun h159 => Seeds.unit59 (r1070 m) (Seeds.swap_last h80) h127 h143 (Seeds.swap_last (Seeds.swap_first h0)) h159)
    (fun h160 => t6396 ctx m h0 h7 h31 h62 h80 h122 h127 h143 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL415 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h127 (Seeds.swap_first h143) (Seeds.swap_last h29))
    (fun h16 => ctx.cL289 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_first h29) h16 (Seeds.swap_last h143) (Seeds.swap_first h127))
    (fun h17 => ctx.cL297 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h127) (Seeds.swap_last h31) (Seeds.swap_first h7) h122)

theorem t6399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => t6397 ctx m h0 h7 h27 h31 h62 h80 h122 h127 h143)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t6398 ctx m h0 h7 h29 h31 h62 h80 h122 h127 h143)

theorem t6400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t6399 ctx m h0 h7 h31 h62 h80 h122 h127 h143)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t6401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six11 (r3926 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL111 (r126 m) h7 h0 h80 h71 h124 (Seeds.swap_last h143))

theorem t6402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h65 : W65 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => ctx.cL455 (r26 m) (Seeds.swap_last h0) h31 h27 h16 h124 (Seeds.swap_first h143))
    (fun h28 => ctx.cL448 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h127) (Seeds.swap_first h143) h31 h28)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL296 (r852 m) h15 (Seeds.swap_first h0) h127 h124 h31 h182)
    (fun h16 => t6402 ctx m h0 h7 h16 h31 h65 h124 h127 h143)
    (fun h17 => ctx.cL617 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h31 h127)

theorem t6404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h80 : W80 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL14 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t6401 ctx m h0 h7 h31 h63 h80 h124 h143 h182)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t6403 ctx m h0 h7 h31 h65 h80 h124 h127 h143 h182)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L684 ctx, L553 ctx, L608 ctx, L383 ctx, L489 ctx, L549 ctx, L619 ctx, L479 ctx, L620 ctx, L545 ctx, L666 ctx, L314 ctx, t6400 ctx, t6404 ctx⟩

end SevenDirections.Checked.B80
