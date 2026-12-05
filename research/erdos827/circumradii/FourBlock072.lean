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

/-! Conditional deductions for the seven-point chord proof, block 73. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B72

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL30 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W79 m → W124 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL224 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W80 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL171 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → W161 m → False
  cL174 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W66 m → W139 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL530 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W138 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL551 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W101 m → W138 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL680 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W156 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL503 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W127 m → W185 m → False
  cL544 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W141 m → W185 m → False
  cL526 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W130 m → W185 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL454 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W182 m → False
  cL464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W184 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  ct5699 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W63 m → W81 m → W98 m → W121 m → W130 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL685 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W81 m → W121 m → False
  cL492 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W64 m → W160 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL466 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W64 m → W131 m → False
  cL370 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W121 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  ct5777 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W79 m → W160 m → False
  ct5781 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W45 m → W79 m → W160 m → False
  ct5782 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W45 m → W79 m → W99 m → W160 m → False

theorem t5700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.five21 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h130) h0)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five36 (r3432 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h66) (Seeds.swap_last h0))
    (fun h160 => ctx.ct5699 m h0 h7 h16 h31 h63 h81 h98 h121 h130 h160)
    (fun h161 => ctx.cL74 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h161) (Seeds.swap_first h0) h121)

theorem t5701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5700 ctx m h0 h7 h16 h31 h63 h66 h81 h98 h121 h130)
    (fun h131 => ctx.cL333 (r722 m) (Seeds.swap_first h0) h16 h131 h81 h98)

theorem t5702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h121 : W121 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => t5701 ctx m h0 h7 h16 h31 h63 h66 h81 h98 h121)
    (fun h99 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL333 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h121 h101 h31)

theorem t5703 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h31 : W31 m) (h63 : W63 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL243 (r878 m) h126 h121 h142 (Seeds.swap_first h31) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL333 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h121 h101 h31)

theorem t5704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL165 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h70) (Seeds.swap_first h121) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => t5703 ctx m h7 h31 h63 h81 h121 h126 h142)
    (fun h143 => ctx.cL87 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h143) h70 h0)

theorem t5705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h81 : W81 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL551 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h97))
    (fun h98 => ctx.cL333 (r722 m) (Seeds.swap_first h0) h16 h131 h81 h98)
    (fun h99 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1814 m) h81 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL333 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h121 h101 h31)

theorem t5706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => t5704 ctx m h0 h7 h16 h31 h63 h70 h81 h121 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t5705 ctx m h0 h7 h16 h31 h63 h81 h121 h131)

theorem t5707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h63 : W63 m) (h81 : W81 m) (h121 : W121 m) : False :=
  branch11 m
    (fun h66 => t5702 ctx m h0 h7 h16 h31 h63 h66 h81 h121)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL530 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h69) h81 (Seeds.swap_first h121))
    (fun h70 => t5706 ctx m h0 h7 h16 h31 h63 h70 h81 h121)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL294 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 h121 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h139 => ctx.cL174 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) h121 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL454 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h31))
    (fun h143 => ctx.cL171 (r26 m) (Seeds.swap_last h0) h31 h28 h16 h65 h121 (Seeds.swap_first h143))

theorem t5709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5708 ctx m h0 h7 h16 h28 h31 h65 h66 h81 h121 h130)
    (fun h131 => ctx.cL333 (r722 m) (Seeds.swap_first h0) h16 h131 h81 h98)

theorem t5710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL103 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_last h7) h31 h16)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t5709 ctx m h0 h7 h16 h28 h31 h65 h66 h81 h98 h121)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h121 : W121 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL704 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h98 => t5710 ctx m h0 h7 h16 h31 h65 h66 h81 h98 h121)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL650 (r156 m) h66 h0 h81 h100 (Seeds.swap_first h121))
    (fun h101 => ctx.cL59 (r156 m) h66 h0 h65 h81 (Seeds.swap_first h101) (Seeds.swap_first h121))

theorem t5712 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h65 : W65 m) (h81 : W81 m) (h121 : W121 m) : False :=
  branch11 m
    (fun h66 => t5711 ctx m h0 h7 h16 h31 h65 h66 h81 h121)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL530 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h69) h81 (Seeds.swap_first h121))
    (fun h70 => ctx.cL30 (r126 m) h7 h0 (Seeds.swap_first h65) h70 h31 h121)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h81 : W81 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t5707 ctx m h0 h7 h16 h31 h63 h81 h121)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t5712 ctx m h0 h7 h16 h31 h65 h81 h121)

theorem L685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h81 : W81 m) (h121 : W121 m) : False :=
  t5713 ctx m h0 h7 h16 h31 h81 h121

theorem t5714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.six72 (r170 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h7) h79 h42 h141 h64 h26)
    (fun h127 => ctx.cL243 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL16 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h130 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t5715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit74 (r3574 m) (Seeds.swap_last (Seeds.swap_first h25)) h42 (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h26 => t5714 ctx m h0 h7 h16 h26 h42 h64 h79 h98 h141 h160)
    (fun h27 => ctx.cL333 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 h98 (Seeds.swap_first h141) h16)
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => ctx.cL617 m h0 h7 h16 h29 h79 h141)

theorem t5716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5715 ctx m h0 h7 h16 h42 h64 h79 h98 h141 h160)
    (fun h99 => ctx.cL190 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) h141 (Seeds.swap_first h160) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL365 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h160)) h0)

theorem t5717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t5716 ctx m h0 h7 h16 h42 h64 h79 h141 h160)
    (fun h142 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h143 => ctx.cL243 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h143) (Seeds.swap_last h160))

theorem t5718 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h97 => ctx.cL218 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h80) (Seeds.swap_first h64) (Seeds.swap_last h31) (Seeds.swap_first h16) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL342 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t5719 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h70 : W70 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit66 (r2215 m) (Seeds.swap_first h126) h42 (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h127 => ctx.cL526 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t5720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL637 (r252 m) h31 (Seeds.swap_last h0) h66 h64 h160)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t5718 ctx m h0 h16 h31 h42 h64 h69 h80 h160)
    (fun h70 => t5719 ctx m h7 h16 h31 h42 h64 h70 h80 h160)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit74 (r3574 m) (Seeds.swap_last (Seeds.swap_first h25)) h42 (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h26 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h27 => Seeds.six7 (r846 m) h160 h80 h32 (Seeds.swap_last h16) (Seeds.swap_first h42) (Seeds.swap_first h0) h27)
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => ctx.cL182 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h32 h160)

theorem t5722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5720 ctx m h0 h7 h16 h31 h42 h64 h80 h160)
    (fun h32 => t5721 ctx m h0 h7 h16 h32 h42 h64 h80 h160)
    (fun h33 => ctx.cL331 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t5723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5717 ctx m h0 h7 h16 h42 h64 h79 h160)
    (fun h80 => t5722 ctx m h0 h7 h16 h42 h64 h80 h160)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL659 m h0 h7 h16 h82 h160)
    (fun h83 => ctx.cL329 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))

theorem L492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h160 : W160 m) : False :=
  t5723 ctx m h0 h7 h16 h42 h64 h160

theorem t5724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL224 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h100 (Seeds.swap_last h0) h28 (Seeds.swap_first h16) (Seeds.swap_last h43))
    (fun h101 => ctx.cL714 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h101) (Seeds.swap_first h16) (Seeds.swap_last h0) (Seeds.swap_last h139))

theorem t5725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL659 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h43) (Seeds.swap_first h67))
    (fun h121 => Seeds.unit72 (r2789 m) (Seeds.swap_last h32) (Seeds.swap_last h139) h43 (Seeds.swap_last (Seeds.swap_first h121)) h100)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => ctx.cL134 m h0 h7 h16 h32 h67 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t5726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t5725 ctx m h0 h7 h16 h29 h32 h43 h63 h67 h100 h139)
    (fun h101 => ctx.cL714 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h101) (Seeds.swap_first h16) (Seeds.swap_last h0) (Seeds.swap_last h139))

theorem t5727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h28 => t5724 ctx m h0 h7 h16 h28 h32 h43 h63 h67 h139)
    (fun h29 => t5726 ctx m h0 h7 h16 h29 h32 h43 h63 h67 h139)

theorem t5728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL584 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h67 (Seeds.swap_first h139) h27)
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => Seeds.six28 (r1718 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h29) h129 h139)

theorem t5729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h80 : W80 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => ctx.cL276 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) h139 (Seeds.swap_first h0) (Seeds.swap_first h32) (Seeds.swap_first h67))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t5728 ctx m h0 h7 h16 h32 h43 h64 h67 h129 h139)
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => ctx.cL143 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h139) h0 (Seeds.swap_last h131))

theorem t5730 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL321 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h99 (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h82))
    (fun h100 => ctx.cL3 (r1808 m) h64 (Seeds.swap_last h82) (Seeds.swap_first h139) (Seeds.swap_last h100))
    (fun h101 => ctx.cL714 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h101) (Seeds.swap_first h16) (Seeds.swap_last h0) (Seeds.swap_last h139))

theorem t5731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t5729 ctx m h0 h7 h16 h32 h43 h64 h67 h80 h139)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t5730 ctx m h0 h16 h32 h43 h64 h67 h82 h139)
    (fun h83 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))

theorem t5732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h43 : W43 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t5727 ctx m h0 h7 h16 h32 h43 h63 h67 h139)
    (fun h64 => t5731 ctx m h0 h7 h16 h32 h43 h64 h67 h139)
    (fun h65 => Seeds.five40 (r518 m) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h32) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t5733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL138 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h81) (Seeds.swap_last h25) (Seeds.swap_last h67) (Seeds.swap_last h0))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL249 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h43 h65 h98)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL243 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t5733 ctx m h0 h7 h33 h43 h65 h67 h81 h98)

theorem t5735 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit111 (r1346 m) h139 h161 h180 h33 (Seeds.swap_first h7) (Seeds.swap_last h98))
    (fun h181 => ctx.cL585 (r1884 m) (Seeds.swap_last h181) (Seeds.swap_last h82) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit66 (r991 m) (Seeds.swap_first h43) (Seeds.swap_first h67) h184 h161)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL243 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h64 => ctx.cL617 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h33) h64 (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h65 => t5735 ctx m h7 h25 h33 h43 h65 h67 h82 h98 h139 h161)

theorem t5737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t5736 ctx m h0 h7 h16 h25 h33 h43 h67 h82 h98 h139 h161)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL218 m h0 h7 h28 h67 h82 h98)
    (fun h29 => ctx.cL448 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h82) (Seeds.swap_last h67))

theorem t5738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => ctx.cL659 m h0 h7 h16 h82 h160)
    (fun h161 => t5737 ctx m h0 h7 h16 h33 h43 h67 h82 h98 h139 h161)

theorem t5739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t5734 ctx m h0 h7 h16 h33 h43 h67 h81 h98 h139)
    (fun h82 => t5738 ctx m h0 h7 h16 h33 h43 h67 h82 h98 h139)
    (fun h83 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))

theorem t5740 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit100 (r2992 m) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h67))

theorem t5741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t5739 ctx m h0 h7 h16 h33 h43 h67 h98 h139)
    (fun h99 => ctx.cL20 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h99) h33)
    (fun h100 => t5740 ctx m h0 h33 h43 h67 h100 h139)
    (fun h101 => ctx.cL93 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) h33 (Seeds.swap_first h16) (Seeds.swap_last h67))

theorem t5742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL165 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h181 => ctx.cL592 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit66 (r991 m) (Seeds.swap_first h43) (Seeds.swap_first h67) h184 h161)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL408 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h43))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t5742 ctx m h0 h7 h16 h35 h43 h67 h98 h139 h161)

theorem t5744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL243 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h64 => t5743 ctx m h0 h7 h16 h35 h43 h64 h67 h98 h139)
    (fun h65 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))

theorem t5745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL29 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL141 (r372 m) h43 (Seeds.swap_last h7) h27 (Seeds.swap_first h99) h16 (Seeds.swap_first h35))
    (fun h28 => ctx.cL312 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) h43 (Seeds.swap_last h28) (Seeds.swap_first h67))
    (fun h29 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t5746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h82 : W82 m) (h99 : W99 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL24 (r126 m) h7 h0 h63 h82 (Seeds.swap_first h126))
    (fun h64 => t5745 ctx m h0 h7 h16 h35 h43 h64 h67 h99 h126)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t5747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h99 : W99 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL399 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h99) h126 (Seeds.swap_first h80) h7)
    (fun h81 => ctx.cL16 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h99 h81 (Seeds.swap_first h16))
    (fun h82 => t5746 ctx m h0 h7 h16 h35 h43 h67 h82 h99 h126 h139)
    (fun h83 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))

theorem t5748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h99 : W99 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => t5747 ctx m h0 h7 h16 h35 h43 h67 h99 h126 h139)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h130 => Seeds.unit59 (r468 m) (Seeds.swap_last h130) h43 h35 (Seeds.swap_last h7) (Seeds.swap_first h99))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t5749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h67 : W67 m) (h101 : W101 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL342 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_first h64) (Seeds.swap_last h67))
    (fun h65 => ctx.cL448 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h156)))

theorem t5750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h101 : W101 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t5749 ctx m h0 h7 h25 h43 h67 h101 h139 h156)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h29 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t5751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h101 : W101 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))
    (fun h81 => ctx.cL391 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_first h81) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h35))
    (fun h82 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h83 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))

theorem t5752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h101 : W101 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL331 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_first h158) (Seeds.swap_last h7) (Seeds.swap_last h43))
    (fun h64 => ctx.cL342 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_first h64) (Seeds.swap_last h67))
    (fun h65 => t5751 ctx m h0 h7 h16 h35 h43 h65 h101 h139)

theorem t5753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h101 : W101 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t5750 ctx m h0 h7 h16 h35 h43 h67 h101 h139 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t5752 ctx m h0 h7 h16 h35 h43 h67 h101 h139 h158)
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t5754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t5744 ctx m h0 h7 h16 h35 h43 h67 h98 h139)
    (fun h99 => t5748 ctx m h0 h7 h16 h35 h43 h67 h99 h139)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t5753 ctx m h0 h7 h16 h35 h43 h67 h101 h139)

theorem t5755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t5732 ctx m h0 h7 h16 h32 h43 h67 h139)
    (fun h33 => t5741 ctx m h0 h7 h16 h33 h43 h67 h139)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t5754 ctx m h0 h7 h16 h35 h43 h67 h139)

theorem L561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h67 : W67 m) (h139 : W139 m) : False :=
  t5755 ctx m h0 h7 h16 h43 h67 h139

theorem t5756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h64 : W64 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL499 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h7) (Seeds.swap_first h0) h64)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h64 : W64 m) (h131 : W131 m) : False :=
  t5756 ctx m h0 h7 h16 h44 h64 h131

theorem t5757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h65 : W65 m) (h121 : W121 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL544 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h157) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => ctx.cL115 (r2000 m) (Seeds.swap_last h142) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL237 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h0))

theorem t5758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h121 : W121 m) (h131 : W131 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL28 (r24 m) (Seeds.swap_last h0) h25 h7 h44 h65)
    (fun h26 => t5757 ctx m h0 h7 h16 h26 h44 h65 h121 h131 h142 h157)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5759 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t5758 ctx m h0 h7 h16 h44 h65 h121 h131 h142 h157)
    (fun h158 => ctx.cL540 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h131) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h159 => Seeds.unit60 (r2045 m) h79 h31 (Seeds.swap_first h159))
    (fun h160 => ctx.cL36 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h161 => ctx.cL140 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_first h161) h7 (Seeds.swap_first h65))

theorem t5760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5759 ctx m h0 h7 h16 h31 h44 h65 h79 h121 h131 h142)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL503 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h131) (Seeds.swap_last h33) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))

theorem t5761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => ctx.cL451 (r126 m) h7 h0 (Seeds.swap_first h65) h44 (Seeds.swap_first h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL454 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h44) (Seeds.swap_first h16) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t5760 ctx m h0 h7 h16 h44 h65 h79 h121 h131 h142)

theorem t5762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5761 ctx m h0 h7 h16 h44 h65 h79 h121 h142)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL36 (r722 m) (Seeds.swap_first h0) h16 h65 (Seeds.swap_first h83))

theorem t5763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t5762 ctx m h0 h7 h16 h44 h65 h121 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h65 : W65 m) (h121 : W121 m) : False :=
  t5763 ctx m h0 h7 h16 h44 h65 h121

theorem t5764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL29 m h0 h7 h16 h81 h120 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h81 : W81 m) (h120 : W120 m) : False :=
  t5764 ctx m h0 h7 h16 h44 h81 h120

theorem t5765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL680 (r170 m) (Seeds.swap_last h7) h79 h61 h0 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL80 (r1202 m) h16 (Seeds.swap_last h45) h31 (Seeds.swap_first h160) h7 h63)
    (fun h64 => ctx.cL548 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_first h79) (Seeds.swap_last h160) h70 h0)
    (fun h65 => ctx.cL30 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h70) h65 h7 h126)

theorem t5766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t5765 ctx m h0 h7 h16 h31 h45 h70 h79 h98 h126 h160)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t5766 ctx m h0 h7 h16 h31 h45 h79 h98 h126 h160 h180)
    (fun h181 => Seeds.unit60 (r611 m) h45 h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)

theorem t5768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h98 : W98 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.six1 (r32 m) (Seeds.swap_first h180) (Seeds.swap_first h130) h31 h7 h98 h66)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h98 : W98 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t5768 ctx m h0 h7 h16 h31 h98 h130 h180)
    (fun h181 => Seeds.unit66 (r145 m) h45 h181 (Seeds.swap_last h130) h16)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)

theorem t5770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h98 : W98 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t5767 ctx m h0 h7 h16 h31 h45 h79 h98 h126 h160)
    (fun h127 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5769 ctx m h0 h7 h16 h31 h45 h79 h98 h130 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t5771 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => ctx.cL52 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h7) h31 (Seeds.swap_first h79) (Seeds.swap_first h101))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL73 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h142 => ctx.cL329 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h143 => ctx.cL241 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h101 (Seeds.swap_last h160) h143 h16)

theorem t5772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => t5771 ctx m h7 h16 h26 h31 h45 h69 h79 h101 h126 h160)
    (fun h27 => ctx.cL143 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_last h16) h69 h27 h101)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => ctx.cL154 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h182)) h31)

theorem t5773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL331 (r126 m) h7 h0 h101 (Seeds.swap_first h126) h180)
    (fun h181 => Seeds.unit60 (r611 m) h45 h126 (Seeds.swap_first h181))
    (fun h182 => t5772 ctx m h0 h7 h16 h31 h45 h69 h79 h101 h126 h160 h182)
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)

theorem t5774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t5773 ctx m h0 h7 h16 h31 h45 h69 h79 h101 h126 h160)
    (fun h70 => ctx.cL219 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h7) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t5775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL52 (r26 m) (Seeds.swap_last h0) h31 h16 (Seeds.swap_first h101) h130 (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit66 (r145 m) h45 h181 (Seeds.swap_last h130) h16)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)

theorem t5776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t5774 ctx m h0 h7 h16 h31 h45 h79 h101 h126 h160)
    (fun h127 => Seeds.unit100 (r3112 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5775 ctx m h0 h16 h31 h45 h79 h101 h130 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t5777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t5770 ctx m h0 h7 h16 h31 h45 h79 h98 h160)
    (fun h99 => ctx.cL20 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45)
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t5776 ctx m h0 h7 h16 h31 h45 h79 h101 h160)

theorem t5778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h26 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h27 => Seeds.five36 (r132 m) h0 h79 h27 (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h160))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.six5 (r3966 m) h29 (Seeds.swap_first h160) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL321 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) h141 (Seeds.swap_first h0) (Seeds.swap_first h32) (Seeds.swap_first h160))
    (fun h142 => ctx.cL329 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h143 => t5778 ctx m h0 h32 h45 h79 h101 h143 h160)

theorem t5780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t5779 ctx m h0 h7 h16 h32 h45 h79 h101 h126 h160)
    (fun h127 => ctx.cL659 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit100 (r359 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h79) (Seeds.swap_last h7) (Seeds.swap_last h160))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t5781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit83 (r4274 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h45))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL329 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t5780 ctx m h0 h7 h16 h32 h45 h79 h101 h160)

theorem t5782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h79 : W79 m) (h99 : W99 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => ctx.cL464 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 h45 h181)
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit100 (r1198 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L685 ctx, L492 ctx, L561 ctx, L466 ctx, L370 ctx, L422 ctx, t5777 ctx, t5781 ctx, t5782 ctx⟩

end SevenDirections.Checked.B72
