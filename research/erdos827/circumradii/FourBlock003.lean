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
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 4. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B3

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cK49 : ∀ m : Model G, W0 m → W7 m → W25 m → W62 m → W120 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL9 : ∀ m : Model G, W0 m → W8 m → W128 m → W185 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  ct241 : ∀ m : Model G, W7 m → W25 m → W35 m → W41 m → W120 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False

theorem t242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h64 : W64 m) (h120 : W120 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r251 m) h25 h37)
    (fun h38 => ctx.cL4 (r1807 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h25) (Seeds.swap_last h38))
    (fun h39 => ctx.cL5 (r1807 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h25) (Seeds.swap_first h39))
    (fun h40 => ctx.cL6 (r1615 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25) (Seeds.swap_last h40))
    (fun h41 => ctx.ct241 m h7 h25 h35 h41 h120)

theorem t243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h64 : W64 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1 (r249 m) h25 h31)
    (fun h32 => ctx.cL4 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h25) (Seeds.swap_last h32))
    (fun h33 => ctx.cL5 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h25) (Seeds.swap_first h33))
    (fun h34 => ctx.cL6 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25) (Seeds.swap_last h34))
    (fun h35 => t242 ctx m h0 h7 h25 h35 h64 h120)

theorem K54 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h64 : W64 m) (h120 : W120 m) : False :=
  t243 ctx m h0 h7 h25 h64 h120

theorem t244 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h99 : W99 m) (h128 : W128 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h62 => Seeds.five3 (r2246 m) (Seeds.swap_last h62) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h83))
    (fun h63 => Seeds.unit72 (r1398 m) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h63) h157 (Seeds.swap_first h0))
    (fun h64 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h65 => Seeds.five6 (r242 m) (Seeds.swap_last h0) h31 h65 (Seeds.swap_first h83) (Seeds.swap_last h128))

theorem t245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h99 : W99 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h157 => t244 ctx m h0 h7 h15 h26 h31 h42 h83 h99 h128 h157)
    (fun h158 => Seeds.five2 (r1208 m) (Seeds.swap_last (Seeds.swap_first h42)) h158 (Seeds.swap_first h142) h7)
    (fun h159 => ctx.cL8 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.five3 (r3372 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h161 => Seeds.five0 (r504 m) h0 h26 (Seeds.swap_first h128) (Seeds.swap_first h161))

theorem t246 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h99 : W99 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit72 (r1403 m) h142 (Seeds.swap_last (Seeds.swap_first h99)) h180 (Seeds.swap_last h28) h128)
    (fun h181 => Seeds.six29 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h161) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7) h142)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.five37 (r1640 m) h142 (Seeds.swap_first h7) h183 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h31))
    (fun h184 => Seeds.unit66 (r517 m) (Seeds.swap_first h28) (Seeds.swap_first h128) (Seeds.swap_first h184) (Seeds.swap_first h99))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t247 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h99 : W99 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.five2 (r1208 m) (Seeds.swap_last (Seeds.swap_first h42)) h158 (Seeds.swap_first h142) h7)
    (fun h159 => ctx.cL8 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.five3 (r3372 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h161 => t246 ctx m h7 h15 h28 h31 h42 h83 h99 h128 h142 h161)

theorem t248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h99 : W99 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => t245 ctx m h0 h7 h15 h26 h31 h42 h83 h99 h128 h142)
    (fun h27 => ctx.cL8 (r782 m) (Seeds.swap_first h42) h27 h7 (Seeds.swap_first h142))
    (fun h28 => t247 ctx m h7 h15 h28 h31 h42 h83 h99 h128 h142)
    (fun h29 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))

theorem t249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.five35 (r246 m) (Seeds.swap_last h0) h97 h15 h83 h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => t248 ctx m h0 h7 h15 h31 h42 h83 h99 h128 h142)
    (fun h100 => Seeds.five35 (r4142 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t250 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h42 : W42 m) (h83 : W83 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => Seeds.five35 (r246 m) (Seeds.swap_last h0) h97 h15 h83 h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.five5 (r1946 m) (Seeds.swap_last (Seeds.swap_first h15)) h142 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.five17 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h142) h7)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t251 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h83 : W83 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.five35 (r390 m) (Seeds.swap_last h7) h96 (Seeds.swap_first h15) h35 h128)
    (fun h97 => Seeds.five35 (r246 m) (Seeds.swap_last h0) h97 h15 h83 h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.six24 (r912 m) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h83)) h142 (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h35)) h128)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h83 : W83 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t249 ctx m h0 h7 h15 h31 h42 h83 h128 h142)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => t250 ctx m h0 h7 h15 h33 h42 h83 h142)
    (fun h34 => Seeds.unit74 (r3550 m) (Seeds.swap_last (Seeds.swap_first h7)) h42 (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => t251 ctx m h0 h7 h15 h35 h83 h128 h142)

theorem t253 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.six33 (r1634 m) h129 (Seeds.swap_last (Seeds.swap_first h42)) h142 (Seeds.swap_last h96) h63 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h64 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t254 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.six33 (r1634 m) h129 (Seeds.swap_last (Seeds.swap_first h42)) h142 (Seeds.swap_last h96) h63 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h64 => Seeds.unit60 (r4236 m) (Seeds.swap_last h15) (Seeds.swap_last h28) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t253 ctx m h7 h15 h26 h35 h42 h83 h96 h129 h142)
    (fun h27 => ctx.cL8 (r782 m) (Seeds.swap_first h42) h27 h7 (Seeds.swap_first h142))
    (fun h28 => t254 ctx m h0 h7 h15 h28 h35 h42 h83 h96 h129 h142)
    (fun h29 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => t255 ctx m h0 h7 h15 h35 h42 h83 h96 h129 h142)
    (fun h97 => Seeds.five35 (r246 m) (Seeds.swap_last h0) h97 h15 h83 h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit66 (r127 m) (Seeds.swap_first h99) h129 h142 h83)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h83 : W83 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five2 (r728 m) h15 (Seeds.swap_first h42) h31 h129)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit74 (r3550 m) (Seeds.swap_last (Seeds.swap_first h7)) h42 (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => t256 ctx m h0 h7 h15 h35 h42 h83 h129 h142)

theorem t258 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h131 : W131 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit60 (r610 m) h15 h157 h181)
    (fun h158 => Seeds.five2 (r1208 m) (Seeds.swap_last (Seeds.swap_first h42)) h158 (Seeds.swap_first h142) h7)
    (fun h159 => ctx.cL8 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.five0 (r540 m) (Seeds.swap_last h26) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h142)))

theorem t259 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h99 : W99 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.five40 (r438 m) h42 (Seeds.swap_first h99) h26 (Seeds.swap_first h15) h180)
    (fun h181 => t258 ctx m h7 h15 h26 h31 h42 h131 h142 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.five37 (r1640 m) h142 (Seeds.swap_first h7) h183 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h31))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.five35 (r246 m) (Seeds.swap_last h0) h97 h15 h83 h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => t259 ctx m h7 h15 h26 h31 h42 h83 h99 h131 h142)
    (fun h100 => Seeds.five35 (r4142 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h83 : W83 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t260 ctx m h0 h7 h15 h26 h31 h42 h83 h131 h142)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => t250 ctx m h0 h7 h15 h33 h42 h83 h142)
    (fun h34 => Seeds.unit74 (r3550 m) (Seeds.swap_last (Seeds.swap_first h7)) h42 (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h83 : W83 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five3 (r3182 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h131))
    (fun h26 => t261 ctx m h0 h7 h15 h26 h42 h83 h131 h142)
    (fun h27 => ctx.cL8 (r782 m) (Seeds.swap_first h42) h27 h7 (Seeds.swap_first h142))
    (fun h28 => ctx.cL7 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_first h142) (Seeds.swap_first h131))
    (fun h29 => ctx.cL10 (r60 m) h42 h7 (Seeds.swap_first h29) (Seeds.swap_first h142) (Seeds.swap_first h131))

theorem t263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h83 : W83 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL6 (r60 m) h42 h7 (Seeds.swap_first h142) (Seeds.swap_last h127))
    (fun h128 => t252 ctx m h0 h7 h15 h42 h83 h128 h142)
    (fun h129 => t257 ctx m h0 h7 h15 h42 h83 h129 h142)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => t262 ctx m h0 h7 h15 h42 h83 h131 h142)

theorem t264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h42 : W42 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => K54 ctx (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h142 h79 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => ctx.cK49 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h81 h142 h42)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t263 ctx m h0 h7 h15 h42 h83 h142)

theorem t265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t264 ctx m h0 h7 h15 h42 h142)
    (fun h16 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L12 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h142 : W142 m) : False :=
  t265 ctx m h0 h7 h42 h142

theorem L13 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h83 : W83 m) : False :=
  Seeds.five2 (r54 m) h8 (Seeds.swap_last h0) h16 h83

theorem t266 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h27 : W27 m) (h47 : W47 m) (h61 : W61 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.five17 (r2184 m) (Seeds.swap_first h61) (Seeds.swap_first h123) (Seeds.swap_last h8) h17 h47)
    (fun h124 => Seeds.unit60 (r2808 m) (Seeds.swap_last h124) h17 h47)
    (fun h125 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))

theorem t267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h27 : W27 m) (h47 : W47 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))
    (fun h61 => t266 ctx m h0 h8 h17 h27 h47 h61 h138)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit60 (r4228 m) (Seeds.swap_last h138) h27 h63)
    (fun h64 => Seeds.unit60 (r2814 m) (Seeds.swap_last h64) (Seeds.swap_last h17) (Seeds.swap_last h47))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t268 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h80 : W80 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit100 (r2269 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h80) (Seeds.swap_first h156) h131 h8)

theorem t269 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h47 : W47 m) (h80 : W80 m) (h99 : W99 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))
    (fun h61 => Seeds.unit60 (r1377 m) h160 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit73 (r2651 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h63) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h8))
    (fun h64 => Seeds.unit60 (r2814 m) (Seeds.swap_last h64) (Seeds.swap_last h17) (Seeds.swap_last h47))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h47 : W47 m) (h80 : W80 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => t268 ctx m h0 h8 h17 h28 h80 h138 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t269 ctx m h8 h17 h28 h47 h80 h99 h138 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h80 : W80 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL8 (r360 m) h8 (Seeds.swap_last h25) h47 h17)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t267 ctx m h0 h8 h17 h27 h47 h99 h138)
    (fun h28 => t270 ctx m h0 h8 h17 h28 h47 h80 h99 h138)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t272 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.five37 (r3630 m) (Seeds.swap_first h17) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h138)) h65)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six29 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_last h47) (Seeds.swap_last h100) h138 (Seeds.swap_first h129) h159)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit61 (r678 m) h17 h0 h66 (Seeds.swap_last h131) (Seeds.swap_last h121))

theorem t273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1587 m) h80 h158 (Seeds.swap_last h28) (Seeds.swap_last h8))
    (fun h159 => t272 ctx m h0 h17 h47 h65 h66 h80 h100 h121 h138 h159)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL8 (r360 m) h8 (Seeds.swap_last h25) h47 h17)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t273 ctx m h0 h8 h17 h28 h47 h65 h66 h80 h100 h121 h138)
    (fun h29 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t275 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.five37 (r3630 m) (Seeds.swap_first h17) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h138)) h65)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.six0 (r2208 m) h100 h131 (Seeds.swap_last h80) h8 (Seeds.swap_last (Seeds.swap_first h123)) h65 h17)

theorem t276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t274 ctx m h0 h8 h17 h47 h65 h66 h80 h100 h121 h138)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t275 ctx m h0 h8 h17 h47 h65 h80 h100 h123 h138)
    (fun h124 => Seeds.unit60 (r2808 m) (Seeds.swap_last h124) h17 h47)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t277 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.five40 (r1118 m) (Seeds.swap_last h121) (Seeds.swap_first h8) (Seeds.swap_last h28) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.six0 (r2208 m) h100 h131 (Seeds.swap_last h80) h8 (Seeds.swap_last (Seeds.swap_first h123)) h65 h17)
    (fun h124 => Seeds.unit60 (r2808 m) (Seeds.swap_last h124) h17 h47)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL8 (r360 m) h8 (Seeds.swap_last h25) h47 h17)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL10 (r2882 m) (Seeds.swap_first h8) h47 (Seeds.swap_last h27) h17 h69)
    (fun h28 => t277 ctx m h0 h8 h17 h28 h47 h65 h80 h100 h131 h138)
    (fun h29 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.five37 (r3630 m) (Seeds.swap_first h17) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h138)) h65)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t278 ctx m h0 h8 h17 h47 h65 h69 h80 h100 h131 h138)

theorem t280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t276 ctx m h0 h8 h17 h47 h65 h66 h80 h100 h138)
    (fun h67 => ctx.cL6 (r2882 m) (Seeds.swap_first h8) h47 h17 h67)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => t279 ctx m h0 h8 h17 h47 h65 h69 h80 h100 h138)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h80 : W80 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit74 (r1425 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h60))
    (fun h61 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => Seeds.unit60 (r2814 m) (Seeds.swap_last h64) (Seeds.swap_last h17) (Seeds.swap_last h47))
    (fun h65 => t280 ctx m h0 h8 h17 h47 h65 h80 h100 h138)

theorem t282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h80 : W80 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL3 (r2882 m) (Seeds.swap_first h8) h47 h96 h17)
    (fun h97 => L12 ctx (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h8) (Seeds.swap_first h17))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t271 ctx m h0 h8 h17 h47 h80 h99 h138)
    (fun h100 => t281 ctx m h0 h8 h17 h47 h80 h100 h138)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) (h80 : W80 m) : False :=
  branch23 m
    (fun h138 => t282 ctx m h0 h8 h17 h47 h80 h138)
    (fun h139 => K54 ctx (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h8))
    (fun h140 => ctx.cK49 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h8))
    (fun h141 => Seeds.unit6 (r1872 m) (Seeds.swap_last h141) h17 h47)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit52 (r1922 m) h17 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last h8) (Seeds.swap_first h47))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t283 ctx m h0 h8 h17 h47 h80)
    (fun h81 => Seeds.unit6 (r1878 m) (Seeds.swap_last h81) (Seeds.swap_last h17) (Seeds.swap_last h47))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L14 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h47 : W47 m) : False :=
  t284 ctx m h0 h8 h17 h47

theorem t285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.six6 (r2714 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h47) (Seeds.swap_last h0))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL6 m h0 h8 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL8 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h14 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => t285 ctx m h0 h8 h15 h28 h32 h47 h125 h129)
    (fun h16 => ctx.cL8 (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => L14 ctx m h0 h8 h17 h47)

theorem t287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => L14 ctx (r876 m) h126 (Seeds.swap_first h0) h125 h8)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t286 ctx m h0 h8 h28 h32 h47 h125 h129)
    (fun h130 => ctx.cL8 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h131 => Seeds.unit60 (r679 m) h47 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h47 : W47 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => t287 ctx m h0 h8 h28 h32 h47 h125)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => Seeds.unit60 (r2088 m) (Seeds.swap_last h125) h35 h47)

theorem t289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h47 : W47 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t288 ctx m h0 h8 h28 h47 h125)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L11 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h47 : W47 m) (h125 : W125 m) : False :=
  t289 ctx m h0 h8 h47 h125

theorem t290 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six27 (r1730 m) (Seeds.swap_first h66) (Seeds.swap_last h125) h0 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h28)) h181 (Seeds.swap_last h44) h35)
    (fun h182 => Seeds.five2 (r1934 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h182) (Seeds.swap_first h128) h0)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.six29 (r852 m) h15 (Seeds.swap_first h184) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) h128)
    (fun h185 => Seeds.five3 (r2328 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_last h185) (Seeds.swap_first h8))

theorem t291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r122 m) h13 h66)
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t290 ctx m h0 h8 h15 h28 h35 h44 h63 h66 h125 h128 h156)
    (fun h16 => ctx.cL8 (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t291 ctx m h0 h8 h28 h35 h44 h63 h66 h125 h128 h156)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.five35 (r180 m) (Seeds.swap_last h8) h68 (Seeds.swap_first h28) (Seeds.swap_first h35) h156)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => L14 ctx (r1688 m) h63 (Seeds.swap_last h70) h0 (Seeds.swap_first h128))
    (fun h71 => Seeds.five16 (r3768 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h0)) h125 h8)

theorem t293 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h125 : W125 m) (h128 : W128 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.six1 (r2880 m) h128 h35 (Seeds.swap_first h28) h83 (Seeds.swap_first h125) h161)

theorem t294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h125 : W125 m) (h128 : W128 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t293 ctx m h0 h8 h13 h28 h35 h63 h125 h128 h161)
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => Seeds.five34 (r1442 m) (Seeds.swap_first h15) h63 h128 (Seeds.swap_last h125) (Seeds.swap_first h161))
    (fun h16 => ctx.cL8 (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h128 : W128 m) : False :=
  branch26 m
    (fun h156 => t292 ctx m h0 h8 h28 h35 h44 h63 h125 h128 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL6 m h0 h8 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t294 ctx m h0 h8 h28 h35 h63 h125 h128 h161)

theorem t296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h125 : W125 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => K54 ctx (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t295 ctx m h0 h8 h28 h35 h44 h63 h125 h128)
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h125 : W125 m) (h128 : W128 m) : False :=
  branch7 m
    (fun h42 => L12 ctx (r60 m) h42 h8 h0 (Seeds.swap_first h125))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t296 ctx m h0 h8 h28 h35 h44 h125 h128)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => L11 ctx m h0 h8 h47 h125)

theorem t298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h125 : W125 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => t297 ctx m h0 h8 h28 h35 h125 h128)

theorem t299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) (h128 : W128 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t298 ctx m h0 h8 h28 h125 h128)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L15 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) (h128 : W128 m) : False :=
  t299 ctx m h0 h8 h125 h128

theorem t300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h68 : W68 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => ctx.cL8 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.five35 (r180 m) (Seeds.swap_last h8) h68 (Seeds.swap_first h28) (Seeds.swap_first h35) h156)

theorem t301 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => t300 ctx m h0 h8 h28 h68 h125 h130 h156)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t301 ctx m h0 h8 h13 h28 h44 h63 h71 h125)

theorem t303 (_ctx : Inputs G) (m : Model G) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h82 : W82 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.five35 (r3600 m) (Seeds.swap_first h34) (Seeds.swap_first h82) (Seeds.swap_last h156) (Seeds.swap_last h181) h125)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.five36 (r782 m) h28 h15 (Seeds.swap_first h125) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h63 : W63 m) (h82 : W82 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => ctx.cL8 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => t303 ctx m h15 h28 h34 h63 h82 h125 h130 h156)
    (fun h35 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r554 m) (Seeds.swap_last h44) (Seeds.swap_last h96) (Seeds.swap_last h156) (Seeds.swap_first h130))
    (fun h97 => Seeds.six30 (r192 m) (Seeds.swap_last h125) (Seeds.swap_last h97) (Seeds.swap_last h8) h28 h44 (Seeds.swap_first h35) h0)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit100 (r1913 m) h184 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => L11 ctx (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h63))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six27 (r1730 m) (Seeds.swap_first h66) (Seeds.swap_last h125) h0 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h28)) h181 (Seeds.swap_last h44) h35)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t305 ctx m h0 h8 h15 h28 h35 h44 h63 h83 h125 h130 h156 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => ctx.cL8 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => t306 ctx m h0 h8 h15 h28 h35 h44 h63 h66 h83 h125 h130 h156)

theorem t308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t304 ctx m h0 h8 h15 h28 h63 h82 h125 h130 h156)
    (fun h83 => t307 ctx m h0 h8 h15 h28 h44 h63 h66 h83 h125 h130 h156)

theorem t309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h71 : W71 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4206 m) (Seeds.swap_last h31) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h32 => ctx.cL8 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h33 => Seeds.unit74 (r2128 m) (Seeds.swap_last (Seeds.swap_first h8)) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.five17 (r3774 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h0)) h125 h8)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t308 ctx m h0 h8 h15 h28 h44 h63 h66 h125 h130 h156)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit52 (r722 m) (Seeds.swap_first h0) h15 h130 h68)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t309 ctx m h0 h8 h28 h71 h125 h130)

theorem t311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t302 ctx m h0 h8 h13 h28 h44 h63 h125 h130 h156)
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t310 ctx m h0 h8 h15 h28 h44 h63 h125 h130 h156)
    (fun h16 => ctx.cL8 (r722 m) (Seeds.swap_first h0) h16 h8 h125)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t311 ctx m h0 h8 h28 h44 h63 h125 h130 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL6 m h0 h8 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.five0 (r270 m) (Seeds.swap_last h8) (Seeds.swap_last h44) (Seeds.swap_last h125) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit74 (r1423 m) (Seeds.swap_first h161) (Seeds.swap_first h125) (Seeds.swap_first h130) h63)

theorem t313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h44 : W44 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => K54 ctx (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t312 ctx m h0 h8 h28 h44 h63 h125 h130)
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t314 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => L12 ctx (r60 m) h42 h8 h0 (Seeds.swap_first h125))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t313 ctx m h0 h8 h28 h44 h125 h130)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL3 m h0 h8 h46 h125)
    (fun h47 => L11 ctx m h0 h8 h47 h125)

theorem t315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t314 ctx m h0 h8 h28 h125 h130)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L16 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) (h130 : W130 m) : False :=
  t315 ctx m h0 h8 h125 h130

theorem t316 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h41 : W41 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch24 m
    (fun h144 => L13 ctx (r908 m) h144 h121 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h145 => L14 ctx (r1124 m) h145 (Seeds.swap_last h121) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h146 => L15 ctx (r2335 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7) (Seeds.swap_last h146))
    (fun h147 => ctx.cL1 (r1841 m) h141 h147)
    (fun h148 => ctx.cL9 (r2170 m) (Seeds.swap_first h25) h41 h7 (Seeds.swap_first h148))
    (fun h149 => L16 ctx (r2335 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7) h149)

theorem t317 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h41 : W41 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => L13 ctx (r902 m) h138 h121 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h139 => L14 ctx (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h140 => L15 ctx (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7) (Seeds.swap_last h140))
    (fun h141 => t316 ctx m h7 h25 h41 h121 h141)
    (fun h142 => ctx.cL9 (r2168 m) (Seeds.swap_first h25) h35 h7 (Seeds.swap_first h142))
    (fun h143 => L16 ctx (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7) h143)

theorem t318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h121 : W121 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r251 m) h25 h37)
    (fun h38 => L11 ctx (r2335 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_last h38) (Seeds.swap_first h7))
    (fun h39 => L12 ctx (r2300 m) (Seeds.swap_first h39) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h121)) h7)
    (fun h40 => ctx.cL3 (r2335 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_last h40) (Seeds.swap_first h7))
    (fun h41 => t317 ctx m h7 h25 h35 h41 h121)

theorem t319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1 (r249 m) h25 h31)
    (fun h32 => L11 ctx (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_last h32) (Seeds.swap_first h7))
    (fun h33 => L12 ctx (r2294 m) (Seeds.swap_first h33) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h121)) h7)
    (fun h34 => ctx.cL3 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_last h34) (Seeds.swap_first h7))
    (fun h35 => t318 ctx m h0 h7 h25 h35 h121)

theorem K55 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (_h64 : W64 m) (h121 : W121 m) : False :=
  t319 ctx m h0 h7 h25 h121

theorem t320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => K54 ctx (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => K55 ctx (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h64 => ctx.cK49 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_first h125) h0)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r294 m) (Seeds.swap_last h25) (Seeds.swap_last h8) (Seeds.swap_last h125))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit52 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))
    (fun h28 => t320 ctx m h0 h8 h28 h125)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L20 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h125 : W125 m) : False :=
  t321 ctx m h0 h8 h125

theorem L18 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h62 : W62 m) (h139 : W139 m) : False :=
  Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨K54 ctx, L12 ctx, L14 ctx, L11 ctx, L15 ctx, L16 ctx, K55 ctx, L20 ctx, L18 ctx⟩

end SevenDirections.Checked.B3
