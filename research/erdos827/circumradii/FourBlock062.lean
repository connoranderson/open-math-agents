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

/-! Conditional deductions for the seven-point chord proof, block 63. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B62

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL102 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W83 m → W126 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL137 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W158 m → W181 m → False
  cL101 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W81 m → W127 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL132 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W138 m → W157 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL303 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W83 m → W125 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL135 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W125 m → W126 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL284 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W96 m → W125 m → W182 m → False
  cL95 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W127 m → W138 m → W182 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  ct4909 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL598 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W127 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  ct4980 : ∀ m : Model G, W0 m → W7 m → W14 m → W100 m → W138 m → W157 m → False
  ct4985 : ∀ m : Model G, W0 m → W7 m → W16 m → W100 m → W138 m → W157 m → False
  ct4986 : ∀ m : Model G, W0 m → W7 m → W17 m → W25 m → W43 m → W100 m → W138 m → W157 m → False

theorem L592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) : False :=
  ctx.ct4909 m h0 h7 h43 h71 h99

theorem t4910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL163 (r126 m) h7 h0 h71 h142 h127)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h71 : W71 m) (h127 : W127 m) : False :=
  t4910 ctx m h0 h7 h44 h71 h127

theorem t4911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL235 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 h0 h68 h27)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL484 (r126 m) h7 h0 (Seeds.swap_first h65) h68 h44)

theorem t4912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL505 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h25))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => t4911 ctx m h0 h7 h27 h44 h68 h81 h97)
    (fun h28 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h29 => ctx.cL484 m h0 h7 h29 h44 h68)

theorem t4913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t4912 ctx m h0 h7 h15 h44 h68 h81 h97 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t4914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h81 : W81 m) (h97 : W97 m) (h128 : W128 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t4913 ctx m h0 h7 h15 h44 h68 h81 h97)
    (fun h69 => ctx.cL20 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h81) (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t4915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h97 : W97 m) (h128 : W128 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t4914 ctx m h0 h7 h15 h44 h81 h97 h128)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))

theorem t4916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h97 : W97 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t4915 ctx m h0 h7 h15 h44 h97 h128)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h97 : W97 m) (h128 : W128 m) : False :=
  t4916 ctx m h0 h7 h44 h97 h128

theorem t4917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six5 (r396 m) (Seeds.swap_last (Seeds.swap_first h125)) h26 h69 (Seeds.swap_last h31) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h32 => ctx.cL140 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_first h125) h32 (Seeds.swap_first h69))
    (fun h33 => ctx.cL263 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h45 (Seeds.swap_first h69))
    (fun h34 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h35 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))

theorem t4918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL173 m h0 h7 h26 h69 h98 h125)
    (fun h99 => t4917 ctx m h0 h7 h26 h45 h61 h69 h99 h125)
    (fun h100 => ctx.cL172 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h101 => ctx.cL172 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h101 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_last h0) (Seeds.swap_first h125))

theorem t4919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL303 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h158) h0)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.six53 (r3074 m) h161 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h7) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL282 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h7) (Seeds.swap_first h69) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL173 m h0 h7 h26 h69 h98 h125)
    (fun h99 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => t4919 ctx m h0 h7 h26 h45 h64 h100 h125 h182)
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t4920 ctx m h0 h7 h26 h45 h64 h69 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL278 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4918 ctx m h0 h7 h26 h45 h61 h69 h125)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t4921 ctx m h0 h7 h26 h45 h64 h69 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h101 : W101 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => ctx.cL160 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h61))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.six53 (r2474 m) h184 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h0) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL282 (r296 m) (Seeds.swap_last h61) h97 (Seeds.swap_last h0) (Seeds.swap_first h45) (Seeds.swap_last h125) (Seeds.swap_first h158))
    (fun h98 => ctx.cL103 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_last h7) (Seeds.swap_first h45))
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t4923 ctx m h0 h7 h27 h45 h61 h69 h101 h125 h158)

theorem t4925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t4924 ctx m h0 h7 h27 h45 h61 h69 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL276 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => ctx.cL278 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t4926 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => Seeds.unit6 (r926 m) (Seeds.swap_last h126) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.six35 (r2160 m) h184 (Seeds.swap_last h32) h7 h16 (Seeds.swap_first h27) h158 h126)
    (fun h185 => Seeds.unit107 (r1386 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h185)) h16 h27 h141)

theorem t4927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t4926 ctx m h0 h7 h16 h27 h32 h69 h125 h126 h141 h158)
    (fun h142 => ctx.cL342 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h143 => ctx.cL234 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 h158 (Seeds.swap_last h32) h126 h143)

theorem t4928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t4927 ctx m h0 h7 h16 h27 h32 h45 h64 h69 h125 h126 h158)
    (fun h127 => ctx.cL68 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h127) (Seeds.swap_last h69) (Seeds.swap_first h0) h125)
    (fun h128 => ctx.cL342 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_first h69))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit100 (r947 m) h131 (Seeds.swap_last h64) h158 (Seeds.swap_last h45) (Seeds.swap_last h69))

theorem t4929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h96 : W96 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit111 (r2844 m) (Seeds.swap_first h96) (Seeds.swap_last h32) (Seeds.swap_first h45) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h64)) h17)
    (fun h128 => ctx.cL342 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_first h69))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit100 (r947 m) h131 (Seeds.swap_last h64) h158 (Seeds.swap_last h45) (Seeds.swap_last h69))

theorem t4930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h96 : W96 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t4929 ctx m h0 h7 h17 h27 h32 h45 h64 h69 h96 h138 h158)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL141 (r1094 m) h45 (Seeds.swap_last h27) h7 (Seeds.swap_first h141) h32 (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h142 => ctx.cL342 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h143 => L592 ctx (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h69)))

theorem t4931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => Seeds.six52 (r1848 m) (Seeds.swap_first h97) h80 h17 (Seeds.swap_last h32) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL342 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_first h184) h64)
    (fun h185 => ctx.cL70 (r3296 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h185) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h69)))

theorem t4932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h69 : W69 m) (h83 : W83 m) (h97 : W97 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => ctx.cL342 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL95 (r3368 m) h83 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h69) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h32)) h0)
    (fun h185 => ctx.cL70 (r3296 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h185) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h69)))

theorem t4933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h97 : W97 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL82 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_last h27) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h80 => t4931 ctx m h0 h7 h17 h27 h32 h64 h69 h80 h97 h125)
    (fun h81 => Seeds.five3 (r4158 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t4932 ctx m h0 h7 h17 h27 h32 h69 h83 h97 h125 h158)

theorem t4934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t4930 ctx m h0 h7 h17 h27 h32 h45 h64 h69 h96 h158)
    (fun h97 => t4933 ctx m h0 h7 h17 h27 h32 h45 h64 h69 h97 h125 h158)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => t4928 ctx m h0 h7 h16 h27 h32 h45 h64 h69 h125 h158)
    (fun h17 => t4934 ctx m h0 h7 h17 h27 h32 h45 h64 h69 h125 h158)

theorem t4936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL135 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h158 h45 (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit111 (r1402 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h0) (Seeds.swap_first h141) (Seeds.swap_last h69))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r55 m) (Seeds.swap_first h69) h138 (Seeds.swap_last h158) h35)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t4936 ctx m h0 h27 h35 h45 h64 h69 h141 h158)
    (fun h142 => ctx.cL342 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h143 => ctx.cL302 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h7 h143 (Seeds.swap_last (Seeds.swap_first h64)))

theorem t4938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL265 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_last h27) h31 (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h32 => t4935 ctx m h0 h7 h27 h32 h45 h64 h69 h125 h158)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t4937 ctx m h0 h7 h27 h35 h45 h64 h69 h158)

theorem t4939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL704 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t4940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4939 ctx m h0 h7 h27 h31 h45 h69 h98 h125 h160)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL82 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h98) (Seeds.swap_last h45) h125 h7)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t4941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL70 (r2552 m) h125 (Seeds.swap_last h160) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h97 => ctx.cL93 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_last (Seeds.swap_first h64)) h97 (Seeds.swap_first h69))
    (fun h98 => t4940 ctx m h0 h7 h27 h45 h69 h98 h125 h160)
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4942 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h96 : W96 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL218 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h64))
    (fun h80 => ctx.cL95 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h45) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h80)) h7)
    (fun h81 => Seeds.five3 (r4158 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h96 : W96 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL93 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 (Seeds.swap_last h14) h27 (Seeds.swap_first h45) h96)
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => t4942 ctx m h7 h16 h27 h35 h45 h64 h69 h96 h161 h182)
    (fun h17 => Seeds.unit6 (r1758 m) (Seeds.swap_last h69) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t4944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h96 : W96 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.cL140 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_first h125) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL123 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h45 h161 h96)
    (fun h35 => t4943 ctx m h0 h7 h27 h35 h45 h64 h69 h96 h161 h182)

theorem t4945 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h97 : W97 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL218 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h64))
    (fun h80 => ctx.cL122 (r446 m) (Seeds.swap_last h97) (Seeds.swap_last h80) (Seeds.swap_first h45) (Seeds.swap_first h64) (Seeds.swap_first h27) (Seeds.swap_first h69) (Seeds.swap_last h161))
    (fun h81 => Seeds.five3 (r4158 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL135 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last h182) h69 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h97))

theorem t4946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t4944 ctx m h0 h7 h27 h45 h64 h69 h96 h125 h161 h182)
    (fun h97 => t4945 ctx m h7 h27 h45 h64 h69 h97 h161 h182)
    (fun h98 => ctx.cL6 (r1850 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_last h98) (Seeds.swap_first h45))
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4947 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL37 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last h140) (Seeds.swap_last h27) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h141 => ctx.cL68 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h126) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h142 => ctx.cL342 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL186 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h125) (Seeds.swap_last h127))
    (fun h80 => ctx.cL342 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h81 => Seeds.five3 (r4158 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h82 => ctx.cL500 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h83 => Seeds.six52 (r2286 m) h45 (Seeds.swap_last h161) (Seeds.swap_last h184) h83 (Seeds.swap_first h27) (Seeds.swap_last h35) h125)

theorem t4949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL186 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h125) (Seeds.swap_last h141))
    (fun h32 => ctx.cL140 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_first h125) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL500 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h125 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h35 => t4948 ctx m h0 h7 h27 h35 h45 h64 h69 h125 h127 h141 h161 h184)

theorem t4950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL68 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL37 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last h140) (Seeds.swap_last h27) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h141 => t4949 ctx m h0 h7 h27 h45 h64 h69 h125 h127 h141 h161 h184)
    (fun h142 => ctx.cL342 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t4951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => t4947 ctx m h7 h27 h45 h64 h69 h125 h126 h161 h184)
    (fun h127 => t4950 ctx m h0 h7 h27 h45 h64 h69 h125 h127 h161 h184)
    (fun h128 => ctx.cL342 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_first h69))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit60 (r624 m) h64 h130 h161)
    (fun h131 => Seeds.unit66 (r483 m) h64 (Seeds.swap_first h161) (Seeds.swap_first h131) h69)

theorem t4952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five13 (r1874 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => t4946 ctx m h0 h7 h27 h45 h64 h69 h125 h161 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t4951 ctx m h0 h7 h27 h45 h64 h69 h125 h161 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t4953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t4938 ctx m h0 h7 h27 h45 h64 h69 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t4941 ctx m h0 h7 h27 h45 h64 h69 h125 h160)
    (fun h161 => t4952 ctx m h0 h7 h27 h45 h64 h69 h125 h161)

theorem t4954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4925 ctx m h0 h7 h27 h45 h61 h69 h125)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t4953 ctx m h0 h7 h27 h45 h64 h69 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h69 : W69 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t4922 ctx m h0 h7 h26 h45 h69 h125)
    (fun h27 => t4954 ctx m h0 h7 h27 h45 h69 h125)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h69 : W69 m) (h125 : W125 m) : False :=
  t4955 ctx m h0 h7 h45 h69 h125

theorem t4956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h100 : W100 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL284 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h61)) h125 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h7))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL203 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h100 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h64 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six5 (r252 m) h125 h61 h45 (Seeds.swap_last h79) (Seeds.swap_last h26) (Seeds.swap_last h0))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => ctx.cL34 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 h66 (Seeds.swap_last (Seeds.swap_first h185)) h45 (Seeds.swap_first h81))
    (fun h82 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t4958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r925 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h180) (Seeds.swap_first h125))
    (fun h181 => ctx.cL329 (r272 m) h61 h66 h100 h181)
    (fun h182 => ctx.cL160 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h61))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => t4957 ctx m h0 h7 h26 h31 h45 h61 h66 h100 h125 h185)

theorem t4959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h70 : W70 m) (h100 : W100 m) (h125 : W125 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL117 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h61) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL160 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h61))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit100 (r2512 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h141))

theorem t4960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h70 : W70 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL214 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h70) h45 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t4959 ctx m h0 h7 h31 h45 h61 h70 h100 h125 h141 h158)
    (fun h142 => ctx.cL102 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h0))
    (fun h143 => ctx.cL164 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_first h125) h143)

theorem t4961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t4958 ctx m h0 h7 h26 h31 h45 h61 h66 h100 h125 h158)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => L584 ctx m h0 h7 h45 h69 h125)
    (fun h70 => t4960 ctx m h0 h7 h26 h31 h45 h61 h70 h100 h125 h158)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t4962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h100 : W100 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4961 ctx m h0 h7 h26 h31 h45 h61 h100 h125 h158)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL246 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h26)) h158 (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h64 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => t4956 ctx m h0 h7 h26 h31 h45 h100 h125 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t4962 ctx m h0 h7 h26 h31 h45 h100 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL20 (r254 m) h31 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t4964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4963 ctx m h0 h7 h26 h31 h45 h100 h125)
    (fun h32 => ctx.cL137 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h45) (Seeds.swap_last h0) h7 h125)
    (fun h33 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => ctx.cL404 m h0 h7 h34 h100 h125)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t4965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t4964 ctx m h0 h7 h26 h45 h100 h125)
    (fun h27 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t4965 ctx m h0 h7 h45 h100 h125

theorem t4966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h99 : W99 m) (h122 : W122 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit74 (r2080 m) (Seeds.swap_first h0) h61 h122 (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h62 => ctx.cL365 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h99) h130)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h99 : W99 m) (h122 : W122 m) (h130 : W130 m) : False :=
  t4966 ctx m h0 h7 h99 h122 h130

theorem t4967 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => ctx.cL147 (r1142 m) h157 (Seeds.swap_last h121) h138 (Seeds.swap_first h129) (Seeds.swap_last h100) (Seeds.swap_first h66))
    (fun h67 => ctx.cL141 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_last h67) (Seeds.swap_last h138) (Seeds.swap_last h129))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h70 => Seeds.six19 (r2480 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t4968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t4967 ctx m h7 h14 h26 h33 h47 h100 h121 h129 h138 h157)
    (fun h130 => ctx.cL175 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_first h100) (Seeds.swap_first h130) h26 h121)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t4969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t4968 ctx m h0 h7 h14 h26 h33 h47 h100 h121 h138 h157)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL101 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h157 h125 h7 h100)

theorem t4970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => t4969 ctx m h0 h7 h14 h26 h33 h47 h100 h138 h157)

theorem t4971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL132 m h0 h7 h14 h25 h33 h138 h157)
    (fun h26 => t4970 ctx m h0 h7 h14 h26 h33 h100 h138 h157)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => ctx.cL286 m h0 h7 h14 h29 h138 h157)

theorem t4972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h123 : W123 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six37 (r1038 m) (Seeds.swap_first h14) h157 (Seeds.swap_last h138) (Seeds.swap_first h123) (Seeds.swap_last h34) (Seeds.swap_last h127) h43)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL105 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h14)) h123 (Seeds.swap_first h0) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t4973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => t4972 ctx m h0 h7 h14 h25 h34 h43 h123 h138 h157)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL404 m h0 h7 h34 h100 h125)

theorem t4974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t4973 ctx m h0 h7 h14 h25 h34 h43 h100 h138 h157)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => ctx.cL286 m h0 h7 h14 h29 h138 h157)

theorem t4975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h81 : W81 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL56 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_last h182) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h26 => ctx.cL225 (r3084 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h47) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h27 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => ctx.cL286 m h0 h7 h14 h29 h138 h157)

theorem t4976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r1166 m) (Seeds.swap_last h157) h138 (Seeds.swap_first h180))
    (fun h181 => Seeds.unit6 (r896 m) h138 h157 h181)
    (fun h182 => t4975 ctx m h0 h7 h14 h34 h47 h81 h100 h138 h157 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL60 m h0 h7 h34 h138 h157 h185)

theorem t4977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h81 : W81 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit72 (r1343 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h61) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h157))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t4976 ctx m h0 h7 h14 h34 h47 h65 h81 h100 h138 h157)

theorem t4978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t4977 ctx m h0 h7 h14 h34 h47 h81 h100 h138 h157)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t4974 ctx m h0 h7 h14 h34 h43 h100 h138 h157)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t4978 ctx m h0 h7 h14 h34 h47 h100 h138 h157)

theorem t4980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL165 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h157) (Seeds.swap_first h14) (Seeds.swap_last h7))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t4971 ctx m h0 h7 h14 h33 h100 h138 h157)
    (fun h34 => t4979 ctx m h0 h7 h14 h34 h100 h138 h157)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t4981 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h124 => Seeds.six73 (r3606 m) (Seeds.swap_first h100) h124 h61 (Seeds.swap_first h16) (Seeds.swap_last h0) (Seeds.swap_last h157) (Seeds.swap_last h138))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t4982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h43 : W43 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4981 ctx m h0 h7 h16 h29 h61 h100 h138 h157)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h64 => ctx.cL70 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h29) (Seeds.swap_first h64) h138 (Seeds.swap_last h0))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => t4982 ctx m h0 h7 h16 h29 h43 h100 h138 h157)

theorem t4984 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h47 : W47 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h26 => Seeds.unit61 (r2094 m) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h138) (Seeds.swap_last h47) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t4985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t4983 ctx m h0 h7 h16 h43 h100 h138 h157)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t4984 ctx m h0 h7 h16 h47 h100 h138 h157)

theorem t4986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h100 : W100 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit111 (r1363 m) (Seeds.swap_first h0) h25 h64 (Seeds.swap_last h157) (Seeds.swap_last h17) (Seeds.swap_first h100))
    (fun h65 => L408 ctx (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h43))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L592 ctx, L598 ctx, L465 ctx, L584 ctx, L408 ctx, L548 ctx, t4980 ctx, t4985 ctx, t4986 ctx⟩

end SevenDirections.Checked.B62
