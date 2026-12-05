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

/-! Conditional deductions for the seven-point chord proof, block 44. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B43

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL208 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W138 m → W157 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL137 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W158 m → W181 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  ct3418 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → W120 m → False
  ct3424 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → W121 m → W126 m → W139 m → False
  ct3425 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → W80 m → W141 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  ct3499 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W126 m → W139 m → W180 m → False
  ct3504 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W120 m → W131 m → W139 m → W180 m → False

theorem t3426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => ctx.cL49 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last h34))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.ct3425 m h0 h8 h17 h34 h63 h71 h80 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r63 m) (Seeds.swap_first h71) (Seeds.swap_last h121) h138 (Seeds.swap_first h17))
    (fun h139 => ctx.ct3424 m h0 h8 h17 h34 h63 h71 h121 h126 h139)
    (fun h140 => Seeds.unit60 (r663 m) h71 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => t3426 ctx m h0 h8 h17 h34 h63 h71 h126 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five35 (r3990 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h81) h8)
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL158 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h139) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t3429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.five37 (r392 m) h78 h42 h71 h17 (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six5 (r446 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h8) (Seeds.swap_first h34) (Seeds.swap_last h0) h42 (Seeds.swap_last h80))
    (fun h81 => t3428 ctx m h0 h8 h17 h34 h42 h63 h71 h81 h121 h139)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h78 : W78 m) (h121 : W121 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r314 m) (Seeds.swap_last h96) h44 h160)
    (fun h97 => Seeds.six54 (r3728 m) h25 (Seeds.swap_first h44) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_last h121) h8 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h34))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL138 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_last h71) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six12 (r4038 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h78) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t3431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => t3430 ctx m h0 h8 h17 h25 h34 h44 h63 h71 h78 h121 h129 h160)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit72 (r1404 m) (Seeds.swap_first h25) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h63)) h139 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3431 ctx m h0 h8 h17 h25 h34 h44 h63 h71 h121 h129 h139 h160)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL71 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h8 (Seeds.swap_first h63) h71)
    (fun h28 => ctx.cL235 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h8))
    (fun h29 => Seeds.five2 (r2934 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44) (Seeds.swap_last h160))

theorem t3433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t3429 ctx m h0 h8 h17 h34 h42 h63 h71 h121 h139)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t3432 ctx m h0 h8 h17 h34 h44 h63 h71 h121 h129 h139 h160)
    (fun h45 => ctx.cL68 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => ctx.cL225 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h78) (Seeds.swap_last h121) (Seeds.swap_first h8))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six49 (r324 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h63))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t3434 ctx m h0 h8 h17 h63 h71 h121 h129 h139 h161 h181)
    (fun h182 => Seeds.unit61 (r1334 m) h161 (Seeds.swap_last h121) h139 (Seeds.swap_last h182) (Seeds.swap_first h63))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.six29 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h17) (Seeds.swap_last h71) h139 h159 (Seeds.swap_first h129))
    (fun h160 => t3433 ctx m h0 h8 h17 h34 h63 h71 h121 h129 h139 h160)
    (fun h161 => t3435 ctx m h0 h8 h17 h34 h63 h71 h121 h129 h139 h161)

theorem t3437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h78 : W78 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_first h78) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL288 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last h141) (Seeds.swap_first h0) (Seeds.swap_last h8) (Seeds.swap_first h44))
    (fun h45 => ctx.cL68 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h129 : W129 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => t3437 ctx m h0 h8 h17 h34 h71 h78 h129 h141)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL186 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_first h34) h0)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t3439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.five36 (r4010 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h141) (Seeds.swap_last h0) (Seeds.swap_last h8))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => t3438 ctx m h0 h8 h17 h34 h63 h71 h129 h141 h185)

theorem t3440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r63 m) (Seeds.swap_first h71) (Seeds.swap_last h121) h138 (Seeds.swap_first h17))
    (fun h139 => t3436 ctx m h0 h8 h17 h34 h63 h71 h121 h129 h139)
    (fun h140 => Seeds.unit60 (r663 m) h71 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => t3439 ctx m h0 h8 h17 h34 h63 h71 h129 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => t3427 ctx m h0 h8 h17 h34 h63 h71 h121 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t3440 ctx m h0 h8 h17 h34 h63 h71 h121 h129)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t3442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) : False :=
  branch20 m
    (fun h120 => ctx.ct3418 m h0 h8 h17 h34 h63 h71 h120)
    (fun h121 => t3441 ctx m h0 h8 h17 h34 h63 h71 h121)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.unit92 (r1389 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h71) (Seeds.swap_first h8) h124 (Seeds.swap_last h34))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L141 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) : False :=
  t3442 ctx m h0 h8 h17 h34 h63 h71

theorem t3443 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h42 : W42 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL214 (r60 m) h42 h8 h25 (Seeds.swap_first h17) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => ctx.cL265 (r4016 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h139) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => ctx.cL68 (r362 m) h8 h42 h83 h17 (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r659 m) h99 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => L141 ctx (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h0) (Seeds.swap_last h8))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t3443 ctx m h8 h17 h25 h42 h63 h83 h99 h131 h139 h161)

theorem t3445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h99 : W99 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six5 (r446 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h8) (Seeds.swap_first h34) (Seeds.swap_last h0) h42 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3444 ctx m h0 h8 h17 h25 h34 h42 h63 h66 h83 h99 h139 h161)

theorem t3446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r2777 m) h66 h42 (Seeds.swap_first h138))
    (fun h139 => t3445 ctx m h0 h8 h17 h25 h34 h42 h63 h66 h99 h139 h161)
    (fun h140 => ctx.cL62 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h8) (Seeds.swap_first h0))
    (fun h141 => ctx.cL281 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => t3446 ctx m h0 h8 h17 h25 h34 h42 h63 h66 h99 h161)
    (fun h67 => Seeds.unit107 (r3576 m) (Seeds.swap_first h17) (Seeds.swap_last h67) (Seeds.swap_first h8) h161 (Seeds.swap_last h63))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => L141 ctx m h0 h8 h17 h34 h63 h71)

theorem t3448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2592 m) (Seeds.swap_last h99) (Seeds.swap_first h156) h42)
    (fun h157 => Seeds.unit59 (r2622 m) (Seeds.swap_last h17) h99 (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL20 (r62 m) h42 h25 (Seeds.swap_first h160))
    (fun h161 => t3447 ctx m h0 h8 h17 h25 h34 h42 h63 h99 h161)

theorem t3449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h78 : W78 m) (h99 : W99 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL165 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h0) (Seeds.swap_last h120))
    (fun h121 => ctx.cL29 (r24 m) (Seeds.swap_last h0) h25 h34 h99 h121 h160)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => ctx.cL278 (r24 m) (Seeds.swap_last h0) h25 h34 h8 h78 h124)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t3450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h99 : W99 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => t3449 ctx m h0 h8 h25 h34 h44 h63 h78 h99 h160)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL278 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h99 (Seeds.swap_last h160) (Seeds.swap_first h83))

theorem t3451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h99 : W99 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL22 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) h66 (Seeds.swap_last h0))
    (fun h67 => t3450 ctx m h0 h8 h17 h25 h34 h44 h63 h67 h99 h160)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => L141 ctx m h0 h8 h17 h34 h63 h71)

theorem t3452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_first h25) (Seeds.swap_first h44))
    (fun h157 => Seeds.unit59 (r2622 m) (Seeds.swap_last h17) h99 (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t3451 ctx m h0 h8 h17 h25 h34 h44 h63 h99 h160)
    (fun h161 => Seeds.unit52 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h99 (Seeds.swap_last h161) (Seeds.swap_last h44))

theorem t3453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) : False :=
  branch7 m
    (fun h42 => t3448 ctx m h0 h8 h17 h25 h34 h42 h63 h99)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t3452 ctx m h0 h8 h17 h25 h34 h44 h63 h99)
    (fun h45 => Seeds.five24 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) h99 (Seeds.swap_last h34) (Seeds.swap_last h17) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h27 : W27 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit59 (r2622 m) (Seeds.swap_last h17) h99 (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL296 (r2592 m) (Seeds.swap_last h99) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h8))
    (fun h161 => ctx.cL145 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 h161 (Seeds.swap_first h63))

theorem t3455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h27 : W27 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r864 m) h120 h27 h63)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t3454 ctx m h0 h8 h17 h27 h34 h63 h99 h124)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t3456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3453 ctx m h0 h8 h17 h25 h34 h63 h99)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t3455 ctx m h0 h8 h17 h27 h34 h63 h99)
    (fun h28 => Seeds.five24 (r3876 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h63) h28)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem L64 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) : False :=
  t3456 ctx m h0 h8 h17 h34 h63 h99

theorem t3457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h71 : W71 m) (h83 : W83 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit80 (r1867 m) (Seeds.swap_last h71) h0 (Seeds.swap_first h97) h17 (Seeds.swap_first h121) (Seeds.swap_last h141))
    (fun h98 => ctx.cL117 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h141 h121 (Seeds.swap_last h8) (Seeds.swap_first h98))
    (fun h99 => ctx.cL117 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h8) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h34 : W34 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => ctx.cL49 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last h34))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit100 (r4064 m) (Seeds.swap_last h126) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h80) (Seeds.swap_first h121))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3457 ctx m h0 h8 h17 h25 h71 h83 h121 h126 h141)

theorem t3459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3458 ctx m h0 h8 h17 h25 h34 h71 h121 h126 h141)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit72 (r2808 m) (Seeds.swap_last h0) h141 (Seeds.swap_last h8) (Seeds.swap_first h180) (Seeds.swap_first h27))
    (fun h28 => ctx.cL49 (r878 m) h126 h121 (Seeds.swap_first h0) h141 (Seeds.swap_last h28) (Seeds.swap_last h180))
    (fun h29 => ctx.cL154 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h29) (Seeds.swap_last h17) h141 h71)

theorem t3460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h121 : W121 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => t3459 ctx m h0 h8 h17 h34 h71 h121 h126 h141 h180)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t3461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r181 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h120)) h180 (Seeds.swap_first h71))
    (fun h121 => t3460 ctx m h0 h8 h17 h34 h71 h121 h141 h180)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t3462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h45 : W45 m) (h71 : W71 m) (h78 : W78 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit107 (r1425 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h78)) h120 (Seeds.swap_last h34) (Seeds.swap_first h8))
    (fun h121 => ctx.cL302 (r1922 m) h17 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h8) h121 (Seeds.swap_last h45))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL103 (r3200 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_first h78) (Seeds.swap_last h123) (Seeds.swap_last h17) (Seeds.swap_first h0))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t3463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h78 : W78 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cK54 (r386 m) (Seeds.swap_last h8) h78 h42 h17 (Seeds.swap_first h141))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL130 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h185)) h8)
    (fun h45 => t3462 ctx m h0 h8 h17 h34 h45 h71 h78 h141 h185)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => t3463 ctx m h0 h8 h17 h34 h71 h78 h141 h185)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL186 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_first h34) h0)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => t3461 ctx m h0 h8 h17 h34 h71 h141 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.five36 (r4010 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h141) (Seeds.swap_last h0) (Seeds.swap_last h8))
    (fun h183 => Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => t3464 ctx m h0 h8 h17 h34 h71 h141 h185)

theorem L59 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h71 : W71 m) (h141 : W141 m) : False :=
  t3465 ctx m h0 h8 h17 h34 h71 h141

theorem t3466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h120 : W120 m) (h128 : W128 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL137 (r26 m) (Seeds.swap_last h0) h31 h17 h120 h139 h184)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit98 (r1733 m) (Seeds.swap_first h120) (Seeds.swap_first h128) h17 h184 (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL137 (r26 m) (Seeds.swap_last h0) h31 h17 h120 h139 h184)
    (fun h32 => ctx.cL302 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_first h8) h129 (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h33 => Seeds.unit98 (r1216 m) (Seeds.swap_last h33) h129 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h17)) h63 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h120 : W120 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => t3466 ctx m h0 h17 h46 h63 h120 h128 h139 h184)
    (fun h129 => t3467 ctx m h0 h8 h17 h46 h63 h120 h129 h139 h184)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t3469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h67 : W67 m) (h78 : W78 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five21 (r324 m) (Seeds.swap_last h31) (Seeds.swap_first h46) (Seeds.swap_last h78) (Seeds.swap_last h184) h120)
    (fun h32 => Seeds.unit100 (r3948 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h46) h63)
    (fun h33 => ctx.cL70 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h120) (Seeds.swap_first h17))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => ctx.cL136 (r1032 m) (Seeds.swap_last h33) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) h120 (Seeds.swap_last (Seeds.swap_first h17)) h184)
    (fun h129 => ctx.cL208 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t3471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h68 : W68 m) (h78 : W78 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five21 (r324 m) (Seeds.swap_last h31) (Seeds.swap_first h46) (Seeds.swap_last h78) (Seeds.swap_last h184) h120)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t3470 ctx m h0 h17 h33 h46 h68 h120 h184)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h78 : W78 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r152 m) h66 h78)
    (fun h67 => t3469 ctx m h0 h17 h46 h63 h67 h78 h120 h184)
    (fun h68 => t3471 ctx m h0 h17 h46 h63 h68 h78 h120 h184)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t3473 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL154 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 (Seeds.swap_last h63) (Seeds.swap_last h46) h156 h17)
    (fun h157 => Seeds.unit83 (r3511 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit52 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) h127 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r2046 m) (Seeds.swap_last h8) (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t3474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit80 (r186 m) (Seeds.swap_first h29) h46 (Seeds.swap_last (Seeds.swap_first h120)) h31 h83 h66)
    (fun h32 => t3473 ctx m h8 h17 h32 h46 h63 h83 h120 h127 h141 h184)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five21 (r1472 m) (Seeds.swap_first h66) h184 (Seeds.swap_first h120) (Seeds.swap_last h25) (Seeds.swap_first h46))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.five3 (r3036 m) (Seeds.swap_last h46) (Seeds.swap_last h27) (Seeds.swap_last h63) (Seeds.swap_last h17))
    (fun h28 => ctx.cL70 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h141))
    (fun h29 => t3474 ctx m h0 h8 h17 h29 h46 h63 h66 h83 h120 h127 h141 h184)

theorem t3476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h120 : W120 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t3475 ctx m h0 h8 h17 h46 h63 h66 h83 h120 h127 h141 h184)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL29 (r3408 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h17) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t3477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h120 : W120 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t3476 ctx m h0 h8 h17 h46 h63 h66 h83 h120 h141 h184)
    (fun h67 => ctx.cL93 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) (Seeds.swap_first h120) (Seeds.swap_last h83) (Seeds.swap_last h8) h17)
    (fun h68 => ctx.cL186 (r3630 m) (Seeds.swap_first h68) (Seeds.swap_first h17) (Seeds.swap_first h83) (Seeds.swap_first h46) (Seeds.swap_first h184) h63)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t3478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h120 : W120 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => t3472 ctx m h0 h17 h46 h63 h78 h120 h184)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3477 ctx m h0 h8 h17 h46 h63 h83 h120 h141 h184)

theorem t3479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t3468 ctx m h0 h8 h17 h46 h63 h120 h139 h184)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t3478 ctx m h0 h8 h17 h46 h63 h120 h141 h184)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3480 (_ctx : Inputs G) (m : Model G) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2329 m) h66 h138 (Seeds.swap_last h46) (Seeds.swap_last h32))
    (fun h67 => Seeds.unit100 (r2394 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h63) h46)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t3481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h138 : W138 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => t3480 ctx m h17 h32 h46 h63 h138 h184)
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h124 : W124 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h157 => Seeds.unit66 (r423 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h157) (Seeds.swap_first h46))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t3481 ctx m h0 h8 h17 h46 h63 h138 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h31 : W31 m) (h46 : W46 m) (h124 : W124 m) (h139 : W139 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL68 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h124) h156 (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h126) (Seeds.swap_first h31))
    (fun h127 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.six26 (r2666 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h0)) h8 (Seeds.swap_last h139))
    (fun h129 => ctx.cL306 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t3484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3483 ctx m h0 h8 h17 h31 h46 h124 h139 h156 h184)
    (fun h32 => Seeds.unit80 (r978 m) h8 (Seeds.swap_last h17) (Seeds.swap_first h63) h139 h32 h156)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h124 : W124 m) (h139 : W139 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL98 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h126) h8 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h127 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL306 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t3486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r2059 m) (Seeds.swap_last h8) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => t3485 ctx m h0 h8 h17 h32 h46 h124 h139 h159 h184)
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t3487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => t3484 ctx m h0 h8 h17 h46 h63 h124 h139 h156 h184)
    (fun h157 => Seeds.unit66 (r423 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h157) (Seeds.swap_first h46))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t3486 ctx m h0 h8 h17 h46 h63 h124 h139 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t3482 ctx m h0 h8 h17 h46 h63 h124 h138 h184)
    (fun h139 => t3487 ctx m h0 h8 h17 h46 h63 h124 h139 h184)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t3489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t3479 ctx m h0 h8 h17 h46 h63 h120 h184)
    (fun h121 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t3488 ctx m h0 h8 h17 h46 h63 h124 h184)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L80 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h184 : W184 m) : False :=
  t3489 ctx m h0 h8 h17 h46 h63 h184

theorem t3490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h46 : W46 m) (h60 : W60 m) (h67 : W67 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL82 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h139))
    (fun h33 => Seeds.unit66 (r3073 m) (Seeds.swap_last h60) (Seeds.swap_last h126) (Seeds.swap_last h33) (Seeds.swap_last h25))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL206 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h17) (Seeds.swap_last h8))

theorem t3491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h60 : W60 m) (h67 : W67 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => Seeds.six1 (r398 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h60) h42 h67 h0)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL270 (r3368 m) h83 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h44)) h180 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => t3490 ctx m h0 h8 h17 h25 h46 h60 h67 h126 h139 h180)
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h60 : W60 m) (h67 : W67 m) (h83 : W83 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t3491 ctx m h0 h8 h17 h25 h60 h67 h83 h97 h121 h126 h139 h180)
    (fun h98 => ctx.cL11 (r1740 m) h180 (Seeds.swap_first h60) h0 (Seeds.swap_first h98))
    (fun h99 => ctx.cL117 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_first h8) (Seeds.swap_last h99))
    (fun h100 => Seeds.five36 (r852 m) (Seeds.swap_first h0) h139 h25 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h67 : W67 m) (h83 : W83 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => t3492 ctx m h0 h8 h17 h25 h60 h67 h83 h121 h126 h139 h180)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.six66 (r2294 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h25) h8)
    (fun h65 => Seeds.six25 (r972 m) (Seeds.swap_first h25) h65 h121 h8 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))

theorem t3494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit6 (r272 m) h67 h78 (Seeds.swap_first h180))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit100 (r4064 m) (Seeds.swap_last h126) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h80) (Seeds.swap_first h121))
    (fun h81 => Seeds.five34 (r1958 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h81) h121 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h25))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t3493 ctx m h0 h8 h17 h25 h67 h83 h121 h126 h139 h180)

theorem t3495 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit6 (r272 m) h67 h78 (Seeds.swap_first h180))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six5 (r446 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h8) (Seeds.swap_first h34) (Seeds.swap_last h0) h42 (Seeds.swap_last h80))
    (fun h81 => Seeds.five21 (r3252 m) (Seeds.swap_first h29) h42 (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h67)) h126)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit100 (r2751 m) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h121) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t3496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h34 : W34 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => t3495 ctx m h0 h8 h17 h29 h34 h42 h67 h121 h126 h139 h180)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL240 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h8) (Seeds.swap_first h44) (Seeds.swap_last h29))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL82 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h139))
    (fun h33 => Seeds.six5 (r890 m) h180 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h29)) h33 h121 h139)
    (fun h34 => t3496 ctx m h0 h8 h17 h29 h34 h67 h121 h126 h139 h180)
    (fun h35 => ctx.cL206 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h17) (Seeds.swap_last h8))

theorem t3498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t3494 ctx m h0 h8 h17 h25 h67 h121 h126 h139 h180)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.five32 (r60 m) h8 h28 (Seeds.swap_last h67) (Seeds.swap_last h126) h180)
    (fun h29 => t3497 ctx m h0 h8 h17 h29 h67 h121 h126 h139 h180)

theorem t3499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t3498 ctx m h0 h8 h17 h67 h121 h126 h139 h180)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => Seeds.unit66 (r1045 m) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t3500 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h67 : W67 m) (h120 : W120 m) (h139 : W139 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit6 (r272 m) h67 h78 (Seeds.swap_first h180))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six5 (r446 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h8) (Seeds.swap_first h34) (Seeds.swap_last h0) h42 (Seeds.swap_last h80))
    (fun h81 => Seeds.five21 (r902 m) (Seeds.swap_last h120) (Seeds.swap_first h159) (Seeds.swap_first h42) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit80 (r1582 m) h67 (Seeds.swap_last (Seeds.swap_first h83)) h34 (Seeds.swap_last h180) (Seeds.swap_last h8) (Seeds.swap_first h120))

theorem t3501 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h67 : W67 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit100 (r2271 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h44) (Seeds.swap_first h180) (Seeds.swap_last h131) (Seeds.swap_last h8))
    (fun h65 => Seeds.five21 (r3602 m) (Seeds.swap_first h44) (Seeds.swap_last h139) (Seeds.swap_first h131) h0 (Seeds.swap_first h65))

theorem t3502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h67 : W67 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => t3500 ctx m h0 h8 h17 h34 h42 h67 h120 h139 h159 h180)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t3501 ctx m h0 h8 h44 h67 h120 h131 h139 h180)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t3503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL82 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h139))
    (fun h33 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h34 => t3502 ctx m h0 h8 h17 h34 h67 h120 h131 h139 h159 h180)
    (fun h35 => ctx.cL206 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h17) (Seeds.swap_last h8))

theorem t3504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h67 : W67 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1160 m) (Seeds.swap_last h139) h156 h180)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.five40 (r1226 m) (Seeds.swap_last h139) (Seeds.swap_first h131) (Seeds.swap_last h158) h8 (Seeds.swap_last h67))
    (fun h159 => t3503 ctx m h0 h8 h17 h67 h120 h131 h139 h159 h180)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => ctx.cL182 (r1118 m) h139 (Seeds.swap_last h120) h161 (Seeds.swap_first h131) (Seeds.swap_first h0) (Seeds.swap_first h67))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L141 ctx, L64 ctx, L59 ctx, L80 ctx, t3499 ctx, t3504 ctx⟩

end SevenDirections.Checked.B43
