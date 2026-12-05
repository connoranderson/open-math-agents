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

/-! Conditional deductions for the seven-point chord proof, block 3. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B2

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cK49 : ∀ m : Model G, W0 m → W7 m → W25 m → W62 m → W120 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  ct132 : ∀ m : Model G, W0 m → W8 m → W28 m → W32 m → W125 m → W158 m → False
  ct144 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W42 m → W125 m → W158 m → False
  ct150 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W44 m → W60 m → W125 m → W158 m → False
  ct157 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W44 m → W63 m → W66 m → W125 m → W158 m → False
  ct158 : ∀ m : Model G, W8 m → W28 m → W35 m → W44 m → W63 m → W70 m → W126 m → W158 m → False
  ct160 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W44 m → W63 m → W70 m → W125 m → W129 m → W158 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL9 : ∀ m : Model G, W0 m → W8 m → W128 m → W185 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  ct241 : ∀ m : Model G, W7 m → W25 m → W35 m → W41 m → W120 m → False

theorem t161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.ct158 m h8 h28 h35 h44 h63 h70 h126 h158)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => ctx.ct160 m h0 h8 h28 h35 h44 h63 h70 h125 h129 h158)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t162 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.ct157 m h0 h8 h28 h35 h44 h63 h66 h125 h158)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t161 ctx m h0 h8 h28 h35 h44 h63 h70 h125 h158)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t163 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => ctx.ct150 m h0 h8 h28 h35 h44 h60 h125 h158)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t162 ctx m h0 h8 h28 h35 h44 h63 h125 h158)
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t164 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.ct144 m h0 h8 h28 h35 h42 h125 h158)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t163 ctx m h0 h8 h28 h35 h44 h125 h158)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => Seeds.unit60 (r2088 m) (Seeds.swap_last h125) h35 h47)

theorem t165 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => ctx.ct132 m h0 h8 h28 h32 h125 h158)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t164 ctx m h0 h8 h28 h35 h125 h158)

theorem t166 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t165 ctx m h0 h8 h28 h125 h158)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L6 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) (h158 : W158 m) : False :=
  t166 ctx m h0 h8 h125 h158

theorem L9 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h128 : W128 m) (h185 : W185 m) : False :=
  Seeds.five3 (r2328 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_last h185) (Seeds.swap_first h8)

theorem t167 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit60 (r3504 m) (Seeds.swap_last h121) h16 h71)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit58 (r3231 m) (Seeds.swap_last h123) (Seeds.swap_first h0) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five17 (r2934 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h0) h71 h16)

theorem t168 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h71 : W71 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five2 (r246 m) (Seeds.swap_last h0) (Seeds.swap_last h61) h71 h16)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit60 (r4226 m) (Seeds.swap_last h126) h28 h64)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t169 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h71 : W71 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit74 (r2153 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t167 ctx m h0 h7 h16 h26 h71 h126)
    (fun h27 => Seeds.unit60 (r3510 m) (Seeds.swap_last h27) (Seeds.swap_last h16) (Seeds.swap_last h71))
    (fun h28 => t168 ctx m h0 h7 h16 h28 h71 h99 h126)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t170 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five2 (r246 m) (Seeds.swap_last h0) (Seeds.swap_last h61) h71 h16)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => ctx.cL8 (r26 m) (Seeds.swap_last h0) h32 h28 h64)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t171 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit74 (r2153 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h27 => Seeds.unit60 (r3510 m) (Seeds.swap_last h27) (Seeds.swap_last h16) (Seeds.swap_last h71))
    (fun h28 => t170 ctx m h0 h7 h16 h28 h32 h71 h99)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t172 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h71 : W71 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL3 (r722 m) (Seeds.swap_first h0) h16 h43 h71)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.five0 (r996 m) (Seeds.swap_last h16) (Seeds.swap_last h45) (Seeds.swap_last h71) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t171 ctx m h0 h7 h16 h32 h47 h71 h99)

theorem t173 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h71 : W71 m) (h99 : W99 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => t172 ctx m h0 h7 h16 h32 h71 h99 h138)
    (fun h139 => Seeds.unit111 (r665 m) (Seeds.swap_last h32) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h7) h99 (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.five21 (r2598 m) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h129)) h143 (Seeds.swap_last h7))

theorem t174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch21 m
    (fun h126 => t169 ctx m h0 h7 h16 h71 h99 h126)
    (fun h127 => Seeds.unit6 (r1032 m) (Seeds.swap_last h127) h16 h71)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t173 ctx m h0 h7 h16 h32 h71 h99 h129)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit52 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h32 => t174 ctx m h0 h7 h16 h32 h71 h99)
    (fun h33 => Seeds.unit6 (r1038 m) (Seeds.swap_last h33) (Seeds.swap_last h16) (Seeds.swap_last h71))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L7 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h71 : W71 m) (h99 : W99 m) : False :=
  t175 ctx m h0 h7 h16 h71 h99

theorem t176 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.six33 (r1848 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h123) (Seeds.swap_last h32) h17 (Seeds.swap_last h100) (Seeds.swap_last h64))

theorem t177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL8 (r4034 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h157 => Seeds.six85 (r1038 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h34) h26 (Seeds.swap_first h182) h157 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => Seeds.five7 (r1164 m) (Seeds.swap_last h158) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => t176 ctx m h0 h7 h26 h32 h42 h64 h100 h123 h182)
    (fun h33 => Seeds.unit59 (r104 m) h182 h42 h100 h7 h33)
    (fun h34 => t177 ctx m h0 h7 h26 h34 h42 h64 h79 h100 h123 h182)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t179 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit52 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h79 h45)
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.six33 (r1848 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h123) (Seeds.swap_last h32) h17 (Seeds.swap_last h100) (Seeds.swap_last h64))

theorem t180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h45 : W45 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL3 (r2 m) h0 h14 h45 h131)
    (fun h15 => Seeds.unit52 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h79 h45)
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.unit61 (r2092 m) h79 h17 (Seeds.swap_first h7) h45 (Seeds.swap_last (Seeds.swap_first h34)))

theorem t181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.six29 (r1806 m) h64 (Seeds.swap_first h156) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t180 ctx m h0 h7 h34 h45 h79 h100 h123 h131)

theorem t182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t181 ctx m h0 h7 h26 h34 h45 h64 h79 h100 h123 h156 h182)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => t179 ctx m h0 h7 h26 h32 h45 h64 h79 h100 h123 h182)
    (fun h33 => Seeds.unit58 (r3828 m) (Seeds.swap_last h33) h26 (Seeds.swap_first h123) (Seeds.swap_last h45) h7)
    (fun h34 => t182 ctx m h0 h7 h26 h34 h45 h64 h79 h100 h123 h182)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t178 ctx m h0 h7 h26 h42 h64 h79 h100 h123 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t183 ctx m h0 h7 h26 h45 h64 h79 h100 h123 h182)
    (fun h46 => Seeds.five6 (r6 m) h7 h0 h46 h100 h123)
    (fun h47 => ctx.cL8 (r2888 m) (Seeds.swap_first h26) h47 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))

theorem t185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit60 (r2827 m) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.five6 (r6 m) h7 h0 h46 h100 h123)
    (fun h47 => ctx.cL8 (r2888 m) (Seeds.swap_first h26) h47 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))

theorem t186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL8 (r4034 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h157 => Seeds.unit107 (r1394 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17))
    (fun h158 => ctx.cL3 (r1736 m) (Seeds.swap_last h123) h182 (Seeds.swap_first h67) h158)
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => Seeds.six1 (r1488 m) h161 h100 h64 h17 (Seeds.swap_last h123) (Seeds.swap_last h182))

theorem t187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h67 : W67 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t186 ctx m h0 h7 h17 h26 h42 h64 h67 h80 h100 h123 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.six28 (r1806 m) (Seeds.swap_last h100) h17 h67 (Seeds.swap_first h45) h64 h0)
    (fun h46 => Seeds.five6 (r6 m) h7 h0 h46 h100 h123)
    (fun h47 => ctx.cL8 (r2888 m) (Seeds.swap_first h26) h47 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))

theorem t188 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h69 : W69 m) (h80 : W80 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r866 m) h126 h33 h69)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t189 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit66 (r303 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h156) (Seeds.swap_first h34))
    (fun h157 => Seeds.unit107 (r1394 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => Seeds.six1 (r1488 m) h161 h100 h64 h17 (Seeds.swap_last h123) (Seeds.swap_last h182))

theorem t190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.six33 (r1848 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h123) (Seeds.swap_last h32) h17 (Seeds.swap_last h100) (Seeds.swap_last h64))
    (fun h33 => t188 ctx m h0 h7 h33 h69 h80 h123 h182)
    (fun h34 => t189 ctx m h0 h7 h17 h26 h34 h64 h80 h100 h123 h182)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six30 (r86 m) (Seeds.swap_first h123) (Seeds.swap_last h66) h7 (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h100) h26)
    (fun h67 => t187 ctx m h0 h7 h17 h26 h64 h67 h80 h100 h123 h182)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => t190 ctx m h0 h7 h17 h26 h64 h69 h80 h100 h123 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t185 ctx m h0 h7 h15 h26 h64 h100 h123 h182)
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => t191 ctx m h0 h7 h17 h26 h64 h80 h100 h123 h182)

theorem t193 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t184 ctx m h0 h7 h26 h64 h79 h100 h123 h182)
    (fun h80 => t192 ctx m h0 h7 h26 h64 h80 h100 h123 h182)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL3 (r366 m) h26 (Seeds.swap_last h7) h83 (Seeds.swap_last (Seeds.swap_first h123)))

theorem t194 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit74 (r1354 m) (Seeds.swap_first h7) h26 h123 (Seeds.swap_last h99))
    (fun h100 => t193 ctx m h0 h7 h26 h64 h100 h123 h182)
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t194 ctx m h0 h7 h26 h64 h123 h182)
    (fun h65 => Seeds.unit52 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L4 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h123 : W123 m) (h182 : W182 m) : False :=
  t195 ctx m h0 h7 h26 h123 h182

theorem t196 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.six24 (r1806 m) h64 (Seeds.swap_last h98) (Seeds.swap_first h79) h34 h0 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h35 => Seeds.five35 (r2318 m) (Seeds.swap_first h123) (Seeds.swap_last h35) (Seeds.swap_last h64) (Seeds.swap_first h98) (Seeds.swap_first h79))

theorem t197 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h15 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.unit72 (r2159 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h17) (Seeds.swap_last h123))

theorem t198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r272 m) h79 h42 h183 (Seeds.swap_first h156))
    (fun h157 => t197 ctx m h0 h7 h26 h34 h42 h64 h79 h100 h123 h157 h183)
    (fun h158 => Seeds.five37 (r3176 m) (Seeds.swap_first h183) (Seeds.swap_first h79) (Seeds.swap_last h158) (Seeds.swap_last h100) (Seeds.swap_first h0))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t199 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h156 : W156 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.six29 (r1806 m) h64 (Seeds.swap_first h156) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123))
    (fun h127 => Seeds.five3 (r3960 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h183) (Seeds.swap_last h79) (Seeds.swap_last h0))
    (fun h128 => Seeds.five6 (r2724 m) (Seeds.swap_last h183) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit72 (r3513 m) (Seeds.swap_last h123) (Seeds.swap_last h34) h130 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h183))
    (fun h131 => Seeds.unit66 (r265 m) h45 h183 (Seeds.swap_last h131) h34)

theorem t200 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => t199 ctx m h0 h7 h26 h34 h45 h64 h79 h100 h123 h156 h183)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.five37 (r3176 m) (Seeds.swap_first h183) (Seeds.swap_first h79) (Seeds.swap_last h158) (Seeds.swap_last h100) (Seeds.swap_first h0))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => t198 ctx m h0 h7 h26 h34 h42 h64 h79 h100 h123 h183)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.five3 (r758 m) h44 h7 (Seeds.swap_first h123) h100)
    (fun h45 => t200 ctx m h0 h7 h26 h34 h45 h64 h79 h100 h123 h183)
    (fun h46 => Seeds.five6 (r6 m) h7 h0 h46 h100 h123)
    (fun h47 => ctx.cL8 (r2888 m) (Seeds.swap_first h26) h47 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))

theorem t202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.five35 (r14 m) h7 h32 h64 (Seeds.swap_first h100) (Seeds.swap_first h183))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => t201 ctx m h0 h7 h26 h34 h64 h79 h100 h123 h183)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t203 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h101 : W101 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.five5 (r1494 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 h101 h34)
    (fun h35 => Seeds.five17 (r4158 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem t204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t196 ctx m h0 h7 h64 h79 h98 h123 h183)
    (fun h99 => Seeds.unit74 (r1354 m) (Seeds.swap_first h7) h26 h123 (Seeds.swap_last h99))
    (fun h100 => t202 ctx m h0 h7 h26 h64 h79 h100 h123 h183)
    (fun h101 => t203 ctx m h0 h7 h26 h64 h101 h123 h183)

theorem t205 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit66 (r303 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h156) (Seeds.swap_first h34))
    (fun h157 => Seeds.unit107 (r1394 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.five3 (r914 m) (Seeds.swap_first h7) h123 (Seeds.swap_first h160) (Seeds.swap_first h80))
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.five2 (r3996 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => t205 ctx m h0 h7 h17 h26 h34 h64 h80 h123)

theorem t207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.six30 (r86 m) (Seeds.swap_first h123) (Seeds.swap_last h66) h7 (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h100) h26)
    (fun h67 => ctx.cL3 (r518 m) h80 (Seeds.swap_last h67) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => t206 ctx m h0 h7 h26 h34 h64 h69 h80 h100 h123)
    (fun h70 => Seeds.unit52 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h183) (Seeds.swap_last h100) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t208 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.five35 (r14 m) h7 h32 h64 (Seeds.swap_first h100) (Seeds.swap_first h183))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => t207 ctx m h0 h7 h26 h34 h64 h80 h100 h123 h183)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit74 (r1354 m) (Seeds.swap_first h7) h26 h123 (Seeds.swap_last h99))
    (fun h100 => t208 ctx m h0 h7 h26 h64 h80 h100 h123 h183)
    (fun h101 => t203 ctx m h0 h7 h26 h64 h101 h123 h183)

theorem t210 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.six29 (r1806 m) h64 (Seeds.swap_first h156) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.six0 (r1488 m) h82 h130 (Seeds.swap_last h98) h26 (Seeds.swap_last h123) h64 h35)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch26 m
    (fun h156 => t210 ctx m h0 h7 h26 h35 h64 h82 h98 h123 h156)
    (fun h157 => Seeds.six62 (r1878 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h82) (Seeds.swap_first h0) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => ctx.cL8 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five2 (r3252 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h160 => Seeds.unit60 (r627 m) h82 h123 (Seeds.swap_first h160))
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t211 ctx m h0 h7 h26 h35 h64 h82 h98 h123)

theorem t213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h82 : W82 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t212 ctx m h0 h7 h26 h64 h82 h98 h123 h183)
    (fun h99 => Seeds.unit74 (r1354 m) (Seeds.swap_first h7) h26 h123 (Seeds.swap_last h99))
    (fun h100 => Seeds.unit52 (r2714 m) (Seeds.swap_last h100) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h101 => Seeds.unit6 (r2004 m) (Seeds.swap_last h82) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t204 ctx m h0 h7 h26 h64 h79 h123 h183)
    (fun h80 => t209 ctx m h0 h7 h26 h64 h80 h123 h183)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t213 ctx m h0 h7 h26 h64 h82 h123 h183)
    (fun h83 => ctx.cL3 (r366 m) h26 (Seeds.swap_last h7) h83 (Seeds.swap_last (Seeds.swap_first h123)))

theorem t215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h123 : W123 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t214 ctx m h0 h7 h26 h64 h123 h183)
    (fun h65 => Seeds.unit52 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L5 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h123 : W123 m) (h183 : W183 m) : False :=
  t215 ctx m h0 h7 h26 h123 h183

theorem t216 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.six27 (r3006 m) (Seeds.swap_first h125) (Seeds.swap_first h42) (Seeds.swap_last h160) h96 h32 (Seeds.swap_first h8) (Seeds.swap_first h69) h126)
    (fun h97 => Seeds.six5 (r384 m) h185 h97 h17 h32 (Seeds.swap_last h80) (Seeds.swap_last h60))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit61 (r3542 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h99) (Seeds.swap_last h32) (Seeds.swap_first h0))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.five2 (r72 m) h32 h0 h28 (Seeds.swap_first h101))

theorem t217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t216 ctx m h0 h8 h17 h28 h32 h42 h60 h69 h80 h125 h126 h160 h185)
    (fun h81 => Seeds.six47 (r1496 m) h0 h69 h81 (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h60)) h185 (Seeds.swap_first h126))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five21 (r3374 m) h83 (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h126)))

theorem t218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t217 ctx m h0 h8 h17 h28 h32 h42 h60 h69 h125 h126 h160 h185)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r270 m) (Seeds.swap_last h8) (Seeds.swap_last h44) (Seeds.swap_last h125) (Seeds.swap_last h160))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))

theorem t219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1335 m) h32 (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => t218 ctx m h0 h8 h17 h28 h32 h60 h69 h125 h126 h160 h185)

theorem t220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => t219 ctx m h0 h8 h17 h28 h32 h60 h69 h125 h126 h160)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h71 : W71 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => L4 ctx (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h140 => Seeds.five20 (r2892 m) (Seeds.swap_first h8) (Seeds.swap_last h140) (Seeds.swap_first h125) h0 (Seeds.swap_first h71))
    (fun h141 => Seeds.unit6 (r1872 m) (Seeds.swap_last h141) h17 h47)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five35 (r2462 m) (Seeds.swap_last h125) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r270 m) (Seeds.swap_last h8) (Seeds.swap_last h44) (Seeds.swap_last h125) (Seeds.swap_last h160))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => t221 ctx m h0 h8 h17 h47 h71 h125 h126 h160)

theorem t223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => t220 ctx m h0 h8 h17 h28 h32 h69 h125 h126 h160)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => t222 ctx m h0 h8 h17 h28 h32 h71 h125 h126 h160)

theorem t224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five35 (r482 m) (Seeds.swap_last h42) (Seeds.swap_last h66) h28 h63 (Seeds.swap_first h125))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r270 m) (Seeds.swap_last h8) (Seeds.swap_last h44) (Seeds.swap_last h125) (Seeds.swap_last h160))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => Seeds.unit59 (r2496 m) h47 (Seeds.swap_first h129) (Seeds.swap_last h32) (Seeds.swap_last h125) (Seeds.swap_first h66))

theorem t225 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h66 : W66 m) (h125 : W125 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t224 ctx m h0 h8 h28 h32 h63 h66 h125 h129 h160)
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h47 : W47 m) (h71 : W71 m) (h80 : W80 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.six33 (r3636 m) (Seeds.swap_first h71) (Seeds.swap_last h8) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h160)) h63 (Seeds.swap_first h80))
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h47 : W47 m) (h71 : W71 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit52 (r1922 m) h17 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last h8) (Seeds.swap_first h47))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t226 ctx m h0 h8 h17 h28 h47 h71 h80 h125 h160)
    (fun h81 => Seeds.unit6 (r1878 m) (Seeds.swap_last h81) (Seeds.swap_last h17) (Seeds.swap_last h47))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five35 (r2462 m) (Seeds.swap_last h125) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r270 m) (Seeds.swap_last h8) (Seeds.swap_last h44) (Seeds.swap_last h125) (Seeds.swap_last h160))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => t227 ctx m h0 h8 h17 h28 h47 h71 h125 h160)

theorem t229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h125 : W125 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => t225 ctx m h0 h8 h28 h32 h66 h125 h129 h160)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => t228 ctx m h0 h8 h17 h28 h32 h71 h125 h160)

theorem t230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t223 ctx m h0 h8 h17 h28 h32 h125 h126 h160)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t229 ctx m h0 h8 h17 h28 h32 h125 h129 h160)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t231 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h69 : W69 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit60 (r2801 m) h126 (Seeds.swap_first h42) (Seeds.swap_first h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.five36 (r1020 m) (Seeds.swap_last h28) h126 (Seeds.swap_first h8) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.five6 (r3986 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h28))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t232 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => t231 ctx m h8 h17 h28 h34 h42 h69 h126 h160 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t232 ctx m h8 h17 h28 h34 h42 h69 h125 h126 h160)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five17 (r3774 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h0)) h125 h8)

theorem t234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h42 : W42 m) (h66 : W66 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.five35 (r482 m) (Seeds.swap_last h42) (Seeds.swap_last h66) h28 h63 (Seeds.swap_first h125))
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => t234 ctx m h0 h8 h28 h42 h66 h125)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five17 (r3774 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h0)) h125 h8)

theorem t236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t233 ctx m h0 h8 h17 h28 h34 h42 h125 h126 h160)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t235 ctx m h0 h8 h17 h28 h34 h42 h125 h129)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t236 ctx m h0 h8 h17 h28 h34 h42 h125 h160)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r270 m) (Seeds.swap_last h8) (Seeds.swap_last h44) (Seeds.swap_last h125) (Seeds.swap_last h160))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => t230 ctx m h0 h8 h17 h28 h32 h125 h160)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => t237 ctx m h0 h8 h17 h28 h34 h125 h160)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t238 ctx m h0 h8 h17 h28 h125 h160)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L10 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h125 : W125 m) (h160 : W160 m) : False :=
  t239 ctx m h0 h8 h17 h125 h160

theorem t240 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h41 : W41 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r899 m) (Seeds.swap_last h120) h144)
    (fun h145 => L7 ctx (r898 m) (Seeds.swap_last h120) h145 (Seeds.swap_first h7) (Seeds.swap_first h25) (Seeds.swap_last h41))
    (fun h146 => ctx.cL8 (r898 m) (Seeds.swap_last h120) h146 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h147 => ctx.cL1 (r1841 m) h141 h147)
    (fun h148 => L9 ctx (r2170 m) (Seeds.swap_first h25) h41 h7 (Seeds.swap_first h148))
    (fun h149 => L10 ctx (r1615 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h149) (Seeds.swap_first h25) (Seeds.swap_last h41))

theorem t241 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h41 : W41 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r897 m) (Seeds.swap_last h120) h138)
    (fun h139 => L7 ctx (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h25) (Seeds.swap_last h35))
    (fun h140 => ctx.cL8 (r896 m) (Seeds.swap_last h120) h140 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h141 => t240 ctx m h7 h25 h41 h120 h141)
    (fun h142 => L9 ctx (r2168 m) (Seeds.swap_first h25) h35 h7 (Seeds.swap_first h142))
    (fun h143 => L10 ctx (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h143) (Seeds.swap_first h25) (Seeds.swap_last h35))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L6 ctx, L9 ctx, L7 ctx, L4 ctx, L5 ctx, L10 ctx, t241 ctx⟩

end SevenDirections.Checked.B2
