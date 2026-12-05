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
import FourLabels39
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 2. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B1

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  ct46 : ∀ m : Model G, W0 m → W8 m → W28 m → W32 m → W46 m → W125 m → False
  ct57 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W46 m → W125 m → W156 m → False
  ct72 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W46 m → W60 m → W125 m → W161 m → False
  ct75 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W46 m → W63 m → W125 m → W161 m → W181 m → False
  ct77 : ∀ m : Model G, W0 m → W8 m → W13 m → W28 m → W35 m → W46 m → W63 m → W125 m → W182 m → False
  ct79 : ∀ m : Model G, W0 m → W8 m → W15 m → W35 m → W46 m → W63 m → W125 m → W161 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL2 : ∀ m : Model G, W0 m → W7 m → W25 m → W80 m → W124 m → False
  cK49 : ∀ m : Model G, W0 m → W7 m → W25 m → W62 m → W120 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  ct132 : ∀ m : Model G, W0 m → W8 m → W28 m → W32 m → W125 m → W158 m → False
  ct144 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W42 m → W125 m → W158 m → False
  ct150 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W44 m → W60 m → W125 m → W158 m → False
  ct157 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W44 m → W63 m → W66 m → W125 m → W158 m → False
  ct158 : ∀ m : Model G, W8 m → W28 m → W35 m → W44 m → W63 m → W70 m → W126 m → W158 m → False
  ct160 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W44 m → W63 m → W70 m → W125 m → W129 m → W158 m → False

theorem t80 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.ct77 m h0 h8 h13 h28 h35 h46 h63 h125 h182)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => ctx.ct79 m h0 h8 h15 h35 h46 h63 h125 h161 h182)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t81 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.ct75 m h0 h8 h28 h35 h46 h63 h125 h161 h181)
    (fun h182 => t80 ctx m h0 h8 h28 h35 h46 h63 h125 h161 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t82 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h64 : W64 m) (h128 : W128 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.five35 (r1020 m) (Seeds.swap_last h28) (Seeds.swap_last h128) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.five0 (r870 m) (Seeds.swap_last h28) (Seeds.swap_last h46) (Seeds.swap_last h64) (Seeds.swap_last h82))
    (fun h83 => Seeds.six33 (r2904 m) h83 h0 (Seeds.swap_first h64) h128 h161 h17 (Seeds.swap_last (Seeds.swap_first h8)))

theorem t83 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r4226 m) (Seeds.swap_last h126) h28 h64)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => t82 ctx m h0 h8 h17 h28 h46 h64 h128 h161)
    (fun h129 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)
    (fun h130 => Seeds.unit60 (r624 m) h64 h130 h161)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t84 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit74 (r2849 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => Seeds.unit60 (r4236 m) (Seeds.swap_last h15) (Seeds.swap_last h28) (Seeds.swap_last h64))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t83 ctx m h0 h8 h17 h28 h35 h46 h64 h125 h161)

theorem t85 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => ctx.ct72 m h0 h8 h28 h35 h46 h60 h125 h161)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t81 ctx m h0 h8 h28 h35 h46 h63 h125 h161)
    (fun h64 => t84 ctx m h0 h8 h28 h35 h46 h64 h125 h161)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t86 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => ctx.ct57 m h0 h8 h28 h35 h46 h125 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t85 ctx m h0 h8 h28 h35 h46 h125 h161)

theorem t87 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h46 : W46 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => ctx.ct46 m h0 h8 h28 h32 h46 h125)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t86 ctx m h0 h8 h28 h35 h46 h125)

theorem t88 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h46 : W46 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t87 ctx m h0 h8 h28 h46 h125)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L3 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h46 : W46 m) (h125 : W125 m) : False :=
  t88 ctx m h0 h8 h46 h125

theorem t89 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h62 : W62 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.five35 (r3134 m) (Seeds.swap_first h62) (Seeds.swap_last h143) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h33))
    (fun h159 => Seeds.five2 (r3302 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h160 => Seeds.unit60 (r2043 m) h80 h25 (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t90 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.six1 m h182 h143 h7 h32 h62 h80)
    (fun h33 => t89 ctx m h0 h7 h25 h33 h62 h80 h124 h143)
    (fun h34 => Seeds.five24 (r1214 m) h34 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h62))
    (fun h35 => Seeds.five24 (r2646 m) h35 (Seeds.swap_first h25) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h143)) h7)

theorem t91 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t90 ctx m h0 h7 h25 h62 h80 h124 h143 h182)
    (fun h183 => Seeds.unit74 (r1330 m) h7 h124 h25 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => Seeds.unit6 (r566 m) (Seeds.swap_last h80) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t92 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h80 : W80 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit74 (r2765 m) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0) (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => t91 ctx m h0 h7 h25 h62 h80 h124 h143)

theorem t93 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h80 : W80 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t92 ctx m h0 h7 h25 h62 h80 h124)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit52 (r2208 m) (Seeds.swap_last (Seeds.swap_first h25)) h65 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h7))

theorem L2 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h80 : W80 m) (h124 : W124 m) : False :=
  t93 ctx m h0 h7 h25 h80 h124

theorem t94 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h62 : W62 m) (h120 : W120 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => L2 ctx (r247 m) h25 (Seeds.swap_last h0) (Seeds.swap_last h62) h20 h120)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => L3 ctx (r1615 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h22) (Seeds.swap_first h25))
    (fun h23 => L3 ctx (r871 m) h120 (Seeds.swap_first h0) (Seeds.swap_last h23) (Seeds.swap_first h62))

theorem t95 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => L2 ctx (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_last h62) h14 h120)
    (fun h15 => t94 ctx m h0 h7 h15 h25 h62 h120)
    (fun h16 => L3 ctx (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_first h25))
    (fun h17 => L3 ctx (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h62))

theorem K49 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h120 : W120 m) : False :=
  t95 ctx m h0 h7 h25 h62 h120

theorem t96 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.six29 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h63) (Seeds.swap_first h182) (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h71))
    (fun h183 => Seeds.five24 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.six1 (r3126 m) (Seeds.swap_last h32) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h8)) h185 (Seeds.swap_first h28) h47)

theorem t97 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.five34 (r1680 m) (Seeds.swap_first h60) (Seeds.swap_first h126) (Seeds.swap_last h8) (Seeds.swap_last h16) h47)
    (fun h61 => Seeds.five2 (r246 m) (Seeds.swap_last h0) (Seeds.swap_last h61) h71 h16)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t96 ctx m h0 h8 h16 h28 h32 h47 h63 h71 h126)
    (fun h64 => Seeds.unit60 (r4226 m) (Seeds.swap_last h126) h28 h64)
    (fun h65 => Seeds.five9 (r30 m) (Seeds.swap_last h0) h8 h16 h65 h71)

theorem t98 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit60 (r1335 m) h32 (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h61 => Seeds.five2 (r246 m) (Seeds.swap_last h0) (Seeds.swap_last h61) h71 h16)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.six29 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h63) (Seeds.swap_first h182) (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h71))
    (fun h64 => Seeds.five6 (r2472 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h64) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h65 => Seeds.five9 (r30 m) (Seeds.swap_last h0) h8 h16 h65 h71)

theorem t99 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.five37 (r3662 m) (Seeds.swap_first h71) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h28))
    (fun h182 => t98 ctx m h0 h8 h16 h28 h32 h71 h129 h182)
    (fun h183 => Seeds.five24 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.six1 (r3126 m) (Seeds.swap_last h32) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h8)) h185 (Seeds.swap_first h28) h47)

theorem t100 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) : False :=
  branch21 m
    (fun h126 => t97 ctx m h0 h8 h16 h28 h32 h47 h71 h126)
    (fun h127 => Seeds.unit6 (r1032 m) (Seeds.swap_last h127) h16 h71)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t99 ctx m h0 h8 h16 h28 h32 h47 h71 h129)
    (fun h130 => K49 ctx (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h71) (Seeds.swap_first h130) (Seeds.swap_last h0))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t101 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) : False :=
  branch7 m
    (fun h42 => Seeds.six64 (r362 m) h42 (Seeds.swap_first h28) h32 h16 h0 h8)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t100 ctx m h0 h8 h16 h28 h32 h47 h71)

theorem t102 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h32 : W32 m) (h71 : W71 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit74 (r2153 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit60 (r3510 m) (Seeds.swap_last h27) (Seeds.swap_last h16) (Seeds.swap_last h71))
    (fun h28 => t101 ctx m h0 h8 h16 h28 h32 h71)
    (fun h29 => Seeds.five18 (r3246 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h0) h71 h16)

theorem t103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h71 : W71 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit52 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h32 => t102 ctx m h0 h8 h16 h32 h71)
    (fun h33 => Seeds.unit6 (r1038 m) (Seeds.swap_last h33) (Seeds.swap_last h16) (Seeds.swap_last h71))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L8 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h71 : W71 m) : False :=
  t103 ctx m h0 h8 h16 h71

theorem t104 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.five3 (r2642 m) (Seeds.swap_first h158) (Seeds.swap_first h182) h60 (Seeds.swap_last h42))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.six28 (r1472 m) (Seeds.swap_first h28) (Seeds.swap_first h126) (Seeds.swap_last h125) (Seeds.swap_last h32) (Seeds.swap_first h60) h184)
    (fun h185 => Seeds.six47 (r3006 m) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_first h8) (Seeds.swap_first h69) (Seeds.swap_first h28) (Seeds.swap_last h60) (Seeds.swap_last h185))

theorem t105 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t104 ctx m h8 h28 h32 h42 h60 h69 h125 h126 h158)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => L8 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h60 : W60 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t105 ctx m h0 h8 h28 h32 h42 h60 h69 h125 h158)
    (fun h70 => Seeds.five40 (r422 m) (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last h8) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.five35 (r2462 m) (Seeds.swap_last h125) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h42))

theorem t107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h70 : W70 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit72 (r1357 m) (Seeds.swap_first h8) h70 (Seeds.swap_last h83) (Seeds.swap_last h126) (Seeds.swap_first h42))
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => L8 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h70 : W70 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit100 (r1669 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h158) (Seeds.swap_first h78) h70 h28)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t107 ctx m h0 h8 h13 h28 h32 h42 h70 h83 h125 h158)

theorem t109 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit100 (r1669 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h158) (Seeds.swap_first h78) h70 h28)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit61 (r1369 m) h8 h15 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h83) (Seeds.swap_last h70))

theorem t110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h70 : W70 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t108 ctx m h0 h8 h13 h28 h32 h42 h70 h125 h158)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t109 ctx m h8 h15 h28 h42 h70 h158)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t111 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.five35 (r482 m) (Seeds.swap_last h42) (Seeds.swap_last h66) h28 h63 (Seeds.swap_first h125))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t110 ctx m h0 h8 h28 h32 h42 h70 h125 h158)
    (fun h71 => Seeds.five35 (r2462 m) (Seeds.swap_last h125) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h42))

theorem t112 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => t106 ctx m h0 h8 h28 h32 h42 h60 h125 h158)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t111 ctx m h0 h8 h28 h32 h42 h63 h125 h158)
    (fun h64 => K49 ctx (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h47 : W47 m) (h60 : W60 m) (h81 : W81 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.five34 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h13 (Seeds.swap_last (Seeds.swap_first h47)) h81)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit74 (r624 m) h81 h47 (Seeds.swap_first h15) h158)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))

theorem t114 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h125 : W125 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => L8 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t115 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h60 : W60 m) (h125 : W125 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t114 ctx m h0 h8 h13 h28 h32 h125 h138 h158)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))

theorem t116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h47 : W47 m) (h60 : W60 m) (h82 : W82 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.five2 (r3684 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.six39 (r2340 m) (Seeds.swap_last h15) h60 (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))

theorem t117 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h60 : W60 m) (h82 : W82 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t115 ctx m h0 h8 h28 h32 h47 h60 h125 h138 h158)
    (fun h139 => Seeds.unit66 (r1981 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h158) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t116 ctx m h0 h8 h32 h47 h60 h82 h125 h141)
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h60 : W60 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => t113 ctx m h0 h8 h32 h47 h60 h81 h125 h158)
    (fun h82 => t117 ctx m h0 h8 h28 h32 h47 h60 h82 h125 h158)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t119 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h63 : W63 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t120 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h125 : W125 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit66 (r31 m) (Seeds.swap_first h81) h126 h158 h47)
    (fun h82 => t119 ctx m h0 h8 h63 h82 h125 h126 h158)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t121 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h47 : W47 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit66 (r1981 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h158) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit6 (r1872 m) (Seeds.swap_last h141) h17 h47)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t122 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h125 : W125 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t120 ctx m h0 h8 h13 h28 h47 h63 h125 h126 h158)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => t121 ctx m h8 h17 h32 h47 h126 h158)

theorem t123 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit52 (r1922 m) h17 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last h8) (Seeds.swap_first h47))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit72 (r706 m) h81 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h138)) h32 (Seeds.swap_last h8))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t124 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.five24 (r2568 m) (Seeds.swap_last h125) (Seeds.swap_first h129) (Seeds.swap_last h32) h47 (Seeds.swap_first h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => t123 ctx m h8 h17 h28 h32 h47 h138 h158)

theorem t125 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h71 : W71 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six29 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h129) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_first h125))
    (fun h182 => Seeds.five37 (r3062 m) (Seeds.swap_first h125) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h32))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.five34 (r728 m) h15 h28 h142 (Seeds.swap_first h125) (Seeds.swap_first h184))
    (fun h185 => Seeds.six0 (r2880 m) h47 h185 h32 h0 (Seeds.swap_first h125) (Seeds.swap_first h28) h71)

theorem t126 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h78 : W78 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r2496 m) h47 (Seeds.swap_first h129) (Seeds.swap_last h32) (Seeds.swap_last h125) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit100 (r1669 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h158) (Seeds.swap_first h78) h70 h28)
    (fun h71 => t125 ctx m h0 h8 h15 h28 h32 h47 h63 h71 h125 h129 h142)

theorem t127 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => t126 ctx m h0 h8 h15 h28 h32 h47 h63 h78 h125 h129 h142 h158)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.five32 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) h0)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t128 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.five24 (r2568 m) (Seeds.swap_last h125) (Seeds.swap_first h129) (Seeds.swap_last h32) h47 (Seeds.swap_first h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t127 ctx m h0 h8 h15 h28 h32 h47 h63 h125 h129 h142 h158)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t129 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t124 ctx m h0 h8 h28 h32 h47 h125 h129 h138 h158)
    (fun h139 => Seeds.unit66 (r1981 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h158) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => t128 ctx m h0 h8 h28 h32 h47 h63 h125 h129 h142 h158)
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t130 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t122 ctx m h0 h8 h28 h32 h47 h63 h125 h126 h158)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => t129 ctx m h0 h8 h28 h32 h47 h63 h125 h129 h158)
    (fun h130 => L8 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t131 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => t118 ctx m h0 h8 h28 h32 h47 h60 h125 h158)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t130 ctx m h0 h8 h28 h32 h47 h63 h125 h158)
    (fun h64 => K49 ctx (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t132 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t112 ctx m h0 h8 h28 h32 h42 h125 h158)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => L3 ctx m h0 h8 h46 h125)
    (fun h47 => t131 ctx m h0 h8 h28 h32 h47 h125 h158)

theorem t133 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h125 : W125 m) (h130 : W130 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r2783 m) h60 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit80 (r762 m) h125 h130 h60 h139 (Seeds.swap_last h35) (Seeds.swap_first h42))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t134 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.six17 (r3156 m) (Seeds.swap_last h83) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t133 ctx m h8 h13 h35 h42 h60 h125 h130 h158)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t135 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h83 : W83 m) (h97 : W97 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit60 (r1330 m) h13 h97 h181)
    (fun h182 => Seeds.five3 (r2642 m) (Seeds.swap_first h158) (Seeds.swap_first h182) h60 (Seeds.swap_last h42))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t134 ctx m h0 h8 h13 h35 h42 h60 h69 h83 h125 h158 h184)
    (fun h185 => Seeds.six47 (r3006 m) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_first h8) (Seeds.swap_first h69) (Seeds.swap_first h28) (Seeds.swap_last h60) (Seeds.swap_last h185))

theorem t136 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h97 => t135 ctx m h0 h8 h13 h28 h35 h42 h60 h69 h83 h97 h125 h158)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.five7 (r2940 m) (Seeds.swap_first h99) (Seeds.swap_first h28) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h13))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t137 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.five37 (r3012 m) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h83 => t136 ctx m h0 h8 h13 h28 h35 h42 h60 h69 h83 h125 h158)

theorem t138 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t137 ctx m h0 h8 h13 h28 h35 h42 h60 h69 h125 h158)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => Seeds.unit58 (r3949 m) (Seeds.swap_last h69) h0 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h8))
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.five6 (r168 m) (Seeds.swap_last h8) (Seeds.swap_last h60) h17 h35 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t139 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h60 : W60 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t138 ctx m h0 h8 h28 h35 h42 h60 h69 h125 h158)
    (fun h70 => Seeds.five40 (r422 m) (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last h8) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t140 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h42 : W42 m) (h70 : W70 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit72 (r1357 m) (Seeds.swap_first h8) h70 (Seeds.swap_last h83) (Seeds.swap_last h126) (Seeds.swap_first h42))
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit66 (r255 m) (Seeds.swap_first h83) h125 (Seeds.swap_first h129) (Seeds.swap_first h70))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t141 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h99 : W99 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit100 (r1669 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h158) (Seeds.swap_first h78) h70 h28)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.five2 (r4014 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h99) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => t140 ctx m h0 h8 h35 h42 h70 h83 h125 h158)

theorem t142 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h97 => Seeds.unit73 (r1228 m) h158 h125 (Seeds.swap_first h0) (Seeds.swap_first h70) (Seeds.swap_last h97) h63)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t141 ctx m h0 h8 h28 h35 h42 h63 h70 h99 h125 h158)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t143 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.five35 (r482 m) (Seeds.swap_last h42) (Seeds.swap_last h66) h28 h63 (Seeds.swap_first h125))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t142 ctx m h0 h8 h28 h35 h42 h63 h70 h125 h158)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t144 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => t139 ctx m h0 h8 h28 h35 h42 h60 h125 h158)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t143 ctx m h0 h8 h28 h35 h42 h63 h125 h158)
    (fun h64 => K49 ctx (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t145 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h130 : W130 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r781 m) (Seeds.swap_first h130) (Seeds.swap_last h60) h96 (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h97 => Seeds.six30 (r192 m) (Seeds.swap_last h125) (Seeds.swap_last h97) (Seeds.swap_last h8) h28 h44 (Seeds.swap_first h35) h0)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.five7 (r2940 m) (Seeds.swap_first h99) (Seeds.swap_first h28) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h13))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t146 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h69 : W69 m) (h83 : W83 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r668 m) (Seeds.swap_first h83) (Seeds.swap_last h13) h44 (Seeds.swap_last h139) (Seeds.swap_first h126))
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t145 ctx m h0 h8 h13 h28 h35 h44 h60 h69 h125 h130 h158)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t147 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.five37 (r3012 m) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h83 => t146 ctx m h0 h8 h13 h28 h35 h44 h60 h69 h83 h125 h139 h158)

theorem t148 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r55 m) (Seeds.swap_first h69) h138 (Seeds.swap_last h158) h35)
    (fun h139 => t147 ctx m h0 h8 h13 h28 h35 h44 h60 h69 h125 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit60 (r2762 m) h60 h44 h142)
    (fun h143 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t149 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h69 : W69 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t148 ctx m h0 h8 h13 h28 h35 h44 h60 h69 h125 h158)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => Seeds.unit74 (r626 m) h69 h35 (Seeds.swap_first h15) (Seeds.swap_last h158))
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.five6 (r168 m) (Seeds.swap_last h8) (Seeds.swap_last h60) h17 h35 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t150 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t149 ctx m h0 h8 h28 h35 h44 h60 h69 h125 h158)
    (fun h70 => Seeds.five40 (r422 m) (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last h8) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t151 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.six35 (r3048 m) h83 (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h125) (Seeds.swap_last h184) (Seeds.swap_first h96))
    (fun h97 => Seeds.six30 (r192 m) (Seeds.swap_last h125) (Seeds.swap_last h97) (Seeds.swap_last h8) h28 h44 (Seeds.swap_first h35) h0)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.six14 (r2904 m) h35 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h158) h83 (Seeds.swap_last h184) (Seeds.swap_first h99) (Seeds.swap_first h28))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t152 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six27 (r1730 m) (Seeds.swap_first h66) (Seeds.swap_last h125) h0 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h28)) h181 (Seeds.swap_last h44) h35)
    (fun h182 => Seeds.six34 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h182) (Seeds.swap_first h125) (Seeds.swap_first h129) h83 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t151 ctx m h0 h8 h28 h35 h44 h83 h125 h158 h184)
    (fun h185 => Seeds.five21 (r3434 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t153 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h83 : W83 m) (h125 : W125 m) (h130 : W130 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.six35 (r3048 m) h83 (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h125) (Seeds.swap_last h184) (Seeds.swap_first h96))
    (fun h97 => Seeds.six30 (r192 m) (Seeds.swap_last h125) (Seeds.swap_last h97) (Seeds.swap_last h8) h28 h44 (Seeds.swap_first h35) h0)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit100 (r1913 m) h184 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t154 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h130 : W130 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six27 (r1730 m) (Seeds.swap_first h66) (Seeds.swap_last h125) h0 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h28)) h181 (Seeds.swap_last h44) h35)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t153 ctx m h0 h8 h15 h28 h35 h44 h83 h125 h130 h158 h184)
    (fun h185 => Seeds.five21 (r3434 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t155 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => t152 ctx m h0 h8 h15 h28 h35 h44 h63 h66 h83 h125 h129 h158)
    (fun h130 => t154 ctx m h0 h8 h15 h28 h35 h44 h63 h66 h83 h125 h130 h158)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t156 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => t155 ctx m h0 h8 h15 h28 h35 h44 h63 h66 h83 h125 h158)

theorem t157 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r122 m) h13 h66)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => t156 ctx m h0 h8 h15 h28 h35 h44 h63 h66 h125 h158)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t158 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit100 (r1669 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h158) (Seeds.swap_first h78) h70 h28)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit72 (r2067 m) (Seeds.swap_last h8) (Seeds.swap_last h158) h44 (Seeds.swap_last (Seeds.swap_first h126)) h81)
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.five21 (r866 m) h126 (Seeds.swap_last h35) (Seeds.swap_last h28) h63 (Seeds.swap_last (Seeds.swap_first h83)))

theorem t159 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit100 (r1669 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h158) (Seeds.swap_first h78) h70 h28)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit66 (r255 m) (Seeds.swap_first h83) h125 (Seeds.swap_first h129) (Seeds.swap_first h70))

theorem t160 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h125 : W125 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.five2 (r3660 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => t159 ctx m h8 h15 h28 h35 h63 h70 h125 h129 h158)
    (fun h16 => L8 ctx (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L3 ctx, L2 ctx, K49 ctx, L8 ctx, t132 ctx, t144 ctx, t150 ctx, t157 ctx, t158 ctx, t160 ctx⟩

end SevenDirections.Checked.B1
