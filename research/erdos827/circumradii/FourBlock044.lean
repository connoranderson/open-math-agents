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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 45. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B44

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL102 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W83 m → W126 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  ct3499 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W126 m → W139 m → W180 m → False
  ct3504 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W120 m → W131 m → W139 m → W180 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL180 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W46 m → W138 m → False
  cL148 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W100 m → W159 m → False
  cL132 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W138 m → W157 m → False
  cL131 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W47 m → W100 m → W158 m → False
  ct3565 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W42 m → W63 m → W120 m → False
  ct3572 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W45 m → W63 m → W120 m → False
  ct3580 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W47 m → W63 m → W120 m → False

theorem t3505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h42 : W42 m) (h60 : W60 m) (h67 : W67 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL82 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h139))
    (fun h33 => ctx.cL121 (r2670 m) h131 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h139))
    (fun h34 => Seeds.unit100 (r946 m) h131 (Seeds.swap_first h60) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h180))
    (fun h35 => ctx.cL206 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h17) (Seeds.swap_last h8))

theorem t3506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h60 : W60 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => t3505 ctx m h0 h8 h17 h42 h60 h67 h131 h139 h161 h180)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2103 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit107 (r662 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h161) (Seeds.swap_last h8) h67 h46)
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h60 : W60 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1160 m) (Seeds.swap_last h139) h156 h180)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.five40 (r1226 m) (Seeds.swap_last h139) (Seeds.swap_first h131) (Seeds.swap_last h158) h8 (Seeds.swap_last h67))
    (fun h159 => ctx.cL311 (r2696 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h159) (Seeds.swap_first h60) (Seeds.swap_first h25) (Seeds.swap_last h139))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => t3506 ctx m h0 h8 h17 h25 h60 h67 h121 h131 h139 h161 h180)

theorem t3508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => t3507 ctx m h0 h8 h17 h25 h60 h67 h121 h131 h139 h180)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.six66 (r2294 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h25) h8)
    (fun h65 => Seeds.six25 (r972 m) (Seeds.swap_first h25) h65 h121 h8 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))

theorem t3509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h67 : W67 m) (h83 : W83 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL82 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h139))
    (fun h33 => ctx.cL121 (r2670 m) h131 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h139))
    (fun h34 => Seeds.six74 (r3198 m) (Seeds.swap_first h0) (Seeds.swap_first h34) h161 (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h35 => ctx.cL206 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h17) (Seeds.swap_last h8))

theorem t3510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit6 (r272 m) h67 h78 (Seeds.swap_first h180))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.five21 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h139) (Seeds.swap_last h80))
    (fun h81 => ctx.cL158 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h161) (Seeds.swap_first h180) (Seeds.swap_first h67) (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3509 ctx m h0 h8 h17 h29 h67 h83 h131 h139 h161 h180)

theorem t3511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1160 m) (Seeds.swap_last h139) h156 h180)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.five40 (r1226 m) (Seeds.swap_last h139) (Seeds.swap_first h131) (Seeds.swap_last h158) h8 (Seeds.swap_last h67))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => t3510 ctx m h0 h8 h17 h29 h67 h121 h131 h139 h161 h180)

theorem t3512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3508 ctx m h0 h8 h17 h25 h67 h121 h131 h139 h180)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL277 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h131) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h17))
    (fun h29 => t3511 ctx m h0 h8 h17 h29 h67 h121 h131 h139 h180)

theorem t3513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => ctx.ct3504 m h0 h8 h17 h67 h120 h131 h139 h180)
    (fun h121 => t3512 ctx m h0 h8 h17 h67 h121 h131 h139 h180)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => Seeds.unit66 (r1045 m) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t3514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.ct3499 m h0 h8 h17 h67 h126 h139 h180)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t3513 ctx m h0 h8 h17 h67 h131 h139 h180)

theorem L177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h139 : W139 m) (h180 : W180 m) : False :=
  t3514 ctx m h0 h8 h17 h67 h139 h180

theorem t3515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h96 : W96 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.six8 (r3686 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h17) (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last h8) (Seeds.swap_first h71))
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit66 (r1023 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_first h32))
    (fun h64 => ctx.cL8 (r26 m) (Seeds.swap_last h0) h32 h28 h64)
    (fun h65 => ctx.cL161 (r2222 m) (Seeds.swap_first h96) h65 h71 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h8))

theorem t3516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => t3515 ctx m h0 h8 h17 h28 h32 h71 h96 h121)
    (fun h97 => Seeds.unit80 (r1867 m) (Seeds.swap_last h71) h0 (Seeds.swap_first h97) h17 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h98 => ctx.cL117 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h141 h121 (Seeds.swap_last h8) (Seeds.swap_first h98))
    (fun h99 => ctx.cL117 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h8) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28)

theorem t3517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.six8 (r1932 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h46) (Seeds.swap_last h96) (Seeds.swap_first h32) (Seeds.swap_last h141))
    (fun h97 => Seeds.unit80 (r1867 m) (Seeds.swap_last h71) h0 (Seeds.swap_first h97) h17 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h98 => ctx.cL117 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h141 h121 (Seeds.swap_last h8) (Seeds.swap_first h98))
    (fun h99 => ctx.cL117 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h8) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit100 (r1911 m) (Seeds.swap_first h121) (Seeds.swap_last h101) (Seeds.swap_first h126) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t3518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h71 : W71 m) (h78 : W78 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL274 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h42) (Seeds.swap_last h141) h29)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL302 (r1922 m) h17 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h8) h121 (Seeds.swap_last h45))
    (fun h46 => t3517 ctx m h0 h8 h17 h29 h32 h46 h71 h121 h126 h141)
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => t3518 ctx m h0 h8 h17 h29 h32 h71 h78 h121 h126 h141)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit80 (r1820 m) h0 (Seeds.swap_last h71) (Seeds.swap_first h29) (Seeds.swap_first h126) h80 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit100 (r2751 m) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h121) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t3520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL165 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h25) (Seeds.swap_last h8))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t3516 ctx m h0 h8 h17 h28 h32 h71 h121 h126 h141)
    (fun h29 => t3519 ctx m h0 h8 h17 h29 h32 h71 h121 h126 h141)

theorem t3521 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h63 : W63 m) (h71 : W71 m) (h96 : W96 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit6 (r1694 m) h63 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit100 (r834 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h96) (Seeds.swap_last h126) h121 h80)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five22 (r1632 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h83)) h63 h28)

theorem t3522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h71 : W71 m) (h96 : W96 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => ctx.cL62 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) h33 (Seeds.swap_last h17) (Seeds.swap_first h60) (Seeds.swap_first h96))
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t3521 ctx m h8 h17 h28 h63 h71 h96 h121 h126 h141)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => ctx.cL161 (r2222 m) (Seeds.swap_first h96) h65 h71 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h8))

theorem t3523 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h96 : W96 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.five36 (r1928 m) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h33)) h29)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit100 (r834 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h96) (Seeds.swap_last h126) h121 h80)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit100 (r2751 m) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h121) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t3524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h33 : W33 m) (h71 : W71 m) (h96 : W96 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t3522 ctx m h0 h8 h17 h28 h33 h71 h96 h121 h126 h141)
    (fun h29 => t3523 ctx m h8 h17 h29 h33 h96 h121 h126 h141)

theorem t3525 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h71 : W71 m) (h101 : W101 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit66 (r3073 m) (Seeds.swap_last h60) (Seeds.swap_last h126) (Seeds.swap_last h33) (Seeds.swap_last h25))
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.six28 (r1922 m) (Seeds.swap_last h33) h63 h0 (Seeds.swap_first h101) h17 (Seeds.swap_last h8))
    (fun h64 => Seeds.five18 (r866 m) h126 h33 (Seeds.swap_last h71) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h65 => Seeds.unit6 (r3444 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t3526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h33 : W33 m) (h71 : W71 m) (h101 : W101 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3525 ctx m h0 h8 h17 h25 h33 h71 h101 h121 h126)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h29 => Seeds.unit100 (r1911 m) (Seeds.swap_first h121) (Seeds.swap_last h101) (Seeds.swap_first h126) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t3527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h33 : W33 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => t3524 ctx m h0 h8 h17 h33 h71 h96 h121 h126 h141)
    (fun h97 => Seeds.unit80 (r1867 m) (Seeds.swap_last h71) h0 (Seeds.swap_first h97) h17 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h98 => ctx.cL117 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h141 h121 (Seeds.swap_last h8) (Seeds.swap_first h98))
    (fun h99 => ctx.cL117 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h8) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t3526 ctx m h0 h8 h17 h33 h71 h101 h121 h126)

theorem t3528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL182 (r252 m) h31 (Seeds.swap_last h0) h71 (Seeds.swap_first h17) h8 h141)
    (fun h32 => t3520 ctx m h0 h8 h17 h32 h71 h121 h126 h141)
    (fun h33 => t3527 ctx m h0 h8 h17 h33 h71 h121 h126 h141)
    (fun h34 => ctx.cL59 m h0 h8 h17 h34 h71 h141)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3529 (ctx : Inputs G) (m : Model G) (h32 : W32 m) (h71 : W71 m) (h101 : W101 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL165 (r1880 m) (Seeds.swap_last h141) (Seeds.swap_last h182) h121 (Seeds.swap_last h101) (Seeds.swap_first h32))
    (fun h183 => Seeds.unit6 (r2576 m) h183 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit80 (r1867 m) (Seeds.swap_last h71) h0 (Seeds.swap_first h97) h17 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t3529 ctx m h32 h71 h101 h121 h129 h141)

theorem t3531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => ctx.cL247 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_first h121) (Seeds.swap_first h60) h141 (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit66 (r1023 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_first h32))
    (fun h64 => ctx.cL8 (r26 m) (Seeds.swap_last h0) h32 h28 h64)
    (fun h65 => ctx.cL161 (r2222 m) (Seeds.swap_first h96) h65 h71 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h8))

theorem t3532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => t3531 ctx m h0 h8 h17 h28 h32 h71 h96 h121 h129 h141)
    (fun h97 => Seeds.unit80 (r1867 m) (Seeds.swap_last h71) h0 (Seeds.swap_first h97) h17 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.five2 (r72 m) h32 h0 h28 (Seeds.swap_first h101))

theorem t3533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3530 ctx m h0 h17 h25 h32 h71 h121 h129 h141)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t3532 ctx m h0 h8 h17 h28 h32 h71 h121 h129 h141)
    (fun h29 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t3534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL182 (r252 m) h31 (Seeds.swap_last h0) h71 (Seeds.swap_first h17) h8 h141)
    (fun h32 => t3533 ctx m h0 h8 h17 h32 h71 h121 h129 h141)
    (fun h33 => Seeds.five7 (r3036 m) (Seeds.swap_first h141) (Seeds.swap_first h8) h129 (Seeds.swap_first h0) (Seeds.swap_last h33))
    (fun h34 => ctx.cL59 m h0 h8 h17 h34 h71 h141)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h71 : W71 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => t3528 ctx m h0 h8 h17 h71 h121 h126 h141)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => t3534 ctx m h0 h8 h17 h71 h121 h129 h141)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem L297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h71 : W71 m) (h121 : W121 m) (h141 : W141 m) : False :=
  t3535 ctx m h0 h8 h17 h71 h121 h141

theorem t3536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.six52 (r1622 m) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h138) (Seeds.swap_first h7) h130)
    (fun h67 => Seeds.six44 (r3128 m) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h25) (Seeds.swap_last h14) (Seeds.swap_last h130) h67 (Seeds.swap_last h98) (Seeds.swap_first h33))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL247 (r246 m) h25 (Seeds.swap_last h0) h71 (Seeds.swap_first h123) (Seeds.swap_last h130))

theorem t3537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL157 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 h123 (Seeds.swap_first h0) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => t3536 ctx m h0 h7 h14 h25 h33 h46 h98 h123 h130 h138)
    (fun h99 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL15 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h100 h46 (Seeds.swap_last h7))
    (fun h101 => ctx.cL197 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h138) (Seeds.swap_first h101) h7)

theorem t3538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL21 (r24 m) (Seeds.swap_last h0) h25 h33 h7 h46 (Seeds.swap_last h122))
    (fun h123 => t3537 ctx m h0 h7 h14 h25 h33 h46 h123 h130 h138)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t3538 ctx m h0 h7 h14 h25 h33 h46 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h138 : W138 m) : False :=
  t3539 ctx m h0 h7 h14 h25 h33 h46 h138

theorem t3540 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h100 : W100 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.six26 (r3290 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14) (Seeds.swap_last h130))
    (fun h182 => Seeds.six26 (r746 m) h25 (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_first h123) h182 h100)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit82 (r4640 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h100) (Seeds.swap_first h159) (Seeds.swap_first h42) h33 h185)

theorem t3541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h100 : W100 m) (h123 : W123 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL251 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_first h25) h159 h126 (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t3540 ctx m h7 h14 h25 h33 h42 h100 h123 h130 h159)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h100 : W100 m) (h123 : W123 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t3541 ctx m h0 h7 h14 h25 h33 h42 h100 h123 h159)
    (fun h43 => Seeds.unit74 (r4299 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h43)) h0)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => ctx.cL15 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h100 h46 (Seeds.swap_last h7))
    (fun h47 => Seeds.unit82 (r4575 m) h100 (Seeds.swap_first h33) (Seeds.swap_last h25) h47 (Seeds.swap_last (Seeds.swap_first h159)) h0)

theorem t3543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL102 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h123 => t3542 ctx m h0 h7 h14 h25 h33 h100 h123 h159)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L148 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h100 : W100 m) (h159 : W159 m) : False :=
  t3543 ctx m h0 h7 h14 h25 h33 h100 h159

theorem t3544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h64 : W64 m) (h67 : W67 m) (h79 : W79 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit6 (r896 m) h138 h157 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.six86 (r3662 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h64) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h25) (Seeds.swap_last h0))
    (fun h184 => ctx.cL20 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h185 => Seeds.six47 (r1806 m) h185 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h33) h64 h0 (Seeds.swap_last h130))

theorem t3545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3544 ctx m h0 h7 h25 h33 h64 h67 h79 h123 h130 h138 h157)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h82 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r879 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h64) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h67 => t3545 ctx m h0 h7 h14 h25 h33 h47 h64 h67 h123 h130 h138 h157)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL247 (r246 m) h25 (Seeds.swap_last h0) h71 (Seeds.swap_first h123) (Seeds.swap_last h130))

theorem t3547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h64 : W64 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL87 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h43 h33)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => L180 ctx m h0 h7 h14 h25 h33 h46 h138)
    (fun h47 => t3546 ctx m h0 h7 h14 h25 h33 h47 h64 h123 h130 h138 h157)

theorem t3548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h82 => Seeds.unit61 (r670 m) (Seeds.swap_first h82) (Seeds.swap_last h43) h14 (Seeds.swap_last h138) (Seeds.swap_first h157))
    (fun h83 => ctx.cL209 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h65) h138 (Seeds.swap_last (Seeds.swap_first h157)))

theorem t3549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h65 : W65 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t3548 ctx m h0 h7 h14 h33 h43 h65 h123 h138 h157)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => L180 ctx m h0 h7 h14 h25 h33 h46 h138)
    (fun h47 => Seeds.unit107 (r2839 m) (Seeds.swap_last h47) h138 (Seeds.swap_first h33) h65 (Seeds.swap_last (Seeds.swap_first h130)))

theorem t3550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h123 : W123 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => t3547 ctx m h0 h7 h14 h25 h33 h64 h123 h130 h138 h157)
    (fun h65 => t3549 ctx m h0 h7 h14 h25 h33 h65 h123 h130 h138 h157)

theorem t3551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => t3550 ctx m h0 h7 h14 h25 h33 h123 h130 h138 h157)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t3551 ctx m h0 h7 h14 h25 h33 h130 h138 h157)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L132 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h138 : W138 m) (h157 : W157 m) : False :=
  t3552 ctx m h0 h7 h14 h25 h33 h138 h157

theorem t3553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five13 (r392 m) h79 (Seeds.swap_last h25) h47 (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL240 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_last (Seeds.swap_first h47)) h100 h81)
    (fun h82 => Seeds.five0 (r1704 m) (Seeds.swap_first h7) h82 (Seeds.swap_first h25) h100)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h47 : W47 m) (h100 : W100 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3553 ctx m h0 h7 h14 h25 h33 h47 h100 h158)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL20 (r2168 m) (Seeds.swap_first h25) h35 h47)

theorem L131 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h47 : W47 m) (h100 : W100 m) (h158 : W158 m) : False :=
  t3554 ctx m h0 h7 h14 h25 h47 h100 h158

theorem t3555 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.five35 (r2552 m) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h34) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h157 => ctx.cL111 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h157 (Seeds.swap_first h26))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.six33 (r368 m) (Seeds.swap_last h7) (Seeds.swap_first h159) h42 (Seeds.swap_first h129) h66 (Seeds.swap_last h120) h26)
    (fun h160 => ctx.cL121 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h42)) h120)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.six26 (r3726 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h96) (Seeds.swap_first h63) h7)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t3555 ctx m h7 h14 h26 h34 h42 h63 h66 h98 h120 h129)
    (fun h99 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h100 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t3557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => ctx.cL143 (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h184 => ctx.cL289 (r62 m) h42 h26 h34 (Seeds.swap_first h63) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t3556 ctx m h0 h7 h14 h26 h34 h42 h63 h66 h120 h129 h140 h185)

theorem t3558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t3557 ctx m h0 h7 h14 h26 h34 h42 h63 h66 h120 h129 h140)
    (fun h141 => Seeds.six1 (r300 m) (Seeds.swap_last (Seeds.swap_first h141)) h120 (Seeds.swap_last h26) h66 h42 (Seeds.swap_last h7))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3558 ctx m h0 h7 h14 h26 h34 h42 h63 h66 h79 h120 h129)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.five21 (r4094 m) (Seeds.swap_first h83) (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t3560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.five13 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h127) (Seeds.swap_first h66) (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3559 ctx m h0 h7 h14 h26 h34 h42 h63 h66 h120 h129)
    (fun h130 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3561 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit6 (r1856 m) h181 h129 (Seeds.swap_first h159))
    (fun h182 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL289 (r62 m) h42 h26 h34 (Seeds.swap_first h63) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit73 (r3761 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h185) (Seeds.swap_last h120) (Seeds.swap_first h26) (Seeds.swap_last h63))

theorem t3562 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r2057 m) h67 h42 (Seeds.swap_first h156))
    (fun h157 => ctx.cL111 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h157 (Seeds.swap_first h26))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t3561 ctx m h26 h34 h42 h63 h67 h120 h129 h159)
    (fun h160 => ctx.cL276 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) h34 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t3562 ctx m h7 h14 h26 h34 h42 h63 h67 h98 h120 h129)
    (fun h99 => Seeds.six39 (r4136 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t3564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r3490 m) h42 h67 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3563 ctx m h0 h7 h14 h26 h34 h42 h63 h67 h120 h129)
    (fun h130 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => t3560 ctx m h0 h7 h14 h26 h34 h42 h63 h66 h120)
    (fun h67 => t3564 ctx m h0 h7 h14 h26 h34 h42 h63 h67 h120)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.five36 (r1088 m) (Seeds.swap_first h42) (Seeds.swap_last h120) h14 (Seeds.swap_last (Seeds.swap_first h63)) h71)

theorem t3566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h96 : W96 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL158 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last h0) h14 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL261 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h140 h159 (Seeds.swap_last h45))
    (fun h130 => ctx.cL244 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h45) h34 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t3566 ctx m h0 h14 h26 h34 h45 h63 h96 h120 h140 h159)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six4 (r152 m) h0 (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_first h140) (Seeds.swap_last h14) h98 (Seeds.swap_first h34))
    (fun h99 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t3568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r1301 m) (Seeds.swap_first h63) (Seeds.swap_last h140) h7 (Seeds.swap_last h156) (Seeds.swap_first h14))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t3567 ctx m h0 h7 h14 h26 h34 h45 h63 h120 h140 h159)
    (fun h160 => ctx.cL98 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h120) h14 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3569 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL60 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last h45) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t3570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h83 : W83 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.five21 (r4094 m) (Seeds.swap_first h83) (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h67 => t3569 ctx m h0 h7 h26 h34 h45 h63 h67 h120 h141)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL277 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h71) (Seeds.swap_last h45))

theorem t3571 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five34 (r998 m) h120 (Seeds.swap_last h34) h141 (Seeds.swap_first h14) (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL45 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h81 h45)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3570 ctx m h0 h7 h14 h26 h34 h45 h63 h83 h120 h141)

theorem t3572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t3568 ctx m h0 h7 h14 h26 h34 h45 h63 h120 h140)
    (fun h141 => t3571 ctx m h0 h7 h14 h26 h34 h45 h63 h120 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r1301 m) (Seeds.swap_first h63) (Seeds.swap_last h140) h7 (Seeds.swap_last h156) (Seeds.swap_first h14))
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL238 m h0 h7 h34 h47 h129 h159)
    (fun h160 => ctx.cL276 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h160) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3574 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL300 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) h120)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3573 ctx m h0 h7 h14 h26 h34 h47 h63 h79 h129 h140)
    (fun h130 => Seeds.five32 (r566 m) (Seeds.swap_last h79) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3575 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t3574 ctx m h0 h7 h14 h26 h34 h47 h63 h79 h120 h140)
    (fun h141 => Seeds.six25 (r1806 m) (Seeds.swap_first h79) h47 h141 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.six73 (r2552 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h156) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL286 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h7)) h34 (Seeds.swap_first h0))
    (fun h160 => Seeds.unit80 (r1727 m) h139 (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3577 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h120 : W120 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r1301 m) (Seeds.swap_first h63) (Seeds.swap_last h140) h7 (Seeds.swap_last h156) (Seeds.swap_first h14))
    (fun h157 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => ctx.cL165 (r2606 m) (Seeds.swap_last h183) (Seeds.swap_last h160) (Seeds.swap_first h120) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3578 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit60 (r615 m) h34 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => t3577 ctx m h7 h14 h26 h34 h47 h63 h120 h140 h183)
    (fun h184 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t3579 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t3576 ctx m h0 h7 h14 h26 h34 h47 h63 h81 h139)
    (fun h140 => t3578 ctx m h0 h7 h14 h26 h34 h47 h63 h81 h120 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3575 ctx m h0 h7 h14 h26 h34 h47 h63 h79 h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3579 ctx m h0 h7 h14 h26 h34 h47 h63 h81 h120)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L177 ctx, L297 ctx, L180 ctx, L148 ctx, L132 ctx, L131 ctx, t3565 ctx, t3572 ctx, t3580 ctx⟩

end SevenDirections.Checked.B44
