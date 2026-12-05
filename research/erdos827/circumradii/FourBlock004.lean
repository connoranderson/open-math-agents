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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 5. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B4

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL252 : ∀ m : Model G, W0 m → W7 m → W16 m → W100 m → W123 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL133 : ∀ m : Model G, W0 m → W7 m → W27 m → W64 m → W159 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  ct401 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W70 m → W79 m → W127 m → W157 m → W185 m → False

theorem L280 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h82 : W82 m) : False :=
  Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0))

theorem L35 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h128 : W128 m) (h143 : W143 m) : False :=
  Seeds.five0 (r528 m) (Seeds.swap_last h0) h8 (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h143)

theorem t322 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h82 : W82 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h181 => Seeds.six86 (r2216 m) (Seeds.swap_last (Seeds.swap_first h28)) h82 (Seeds.swap_first h181) (Seeds.swap_last h143) (Seeds.swap_last h8) h42)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit6 (r2600 m) (Seeds.swap_last h183) h131 h143)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t323 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h131 : W131 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit6 (r848 m) h15 (Seeds.swap_first h42) (Seeds.swap_first h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit6 (r552 m) (Seeds.swap_last h80) h8 (Seeds.swap_first h143))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t322 ctx m h8 h15 h28 h42 h82 h131 h143 h156)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t324 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t323 ctx m h8 h15 h28 h42 h131 h143 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit6 (r2606 m) (Seeds.swap_last h159) (Seeds.swap_last h131) (Seeds.swap_last h143))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t325 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t324 ctx m h8 h15 h28 h34 h42 h131 h143)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r558 m) (Seeds.swap_last h44) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five3 (r1926 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h33 => Seeds.five5 (r2358 m) h131 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h143) h8)
    (fun h34 => t325 ctx m h8 h15 h28 h34 h131 h143)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five3 (r1848 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h143) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.five11 (r1014 m) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h8) h143)
    (fun h28 => t326 ctx m h0 h8 h15 h28 h131 h143)
    (fun h29 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL20 (r134 m) h13 (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => t327 ctx m h0 h8 h15 h131 h143)
    (fun h16 => ctx.cL20 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h143) h8)
    (fun h17 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem L36 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h131 : W131 m) (h143 : W143 m) : False :=
  t328 ctx m h0 h8 h131 h143

theorem t329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cL10 (r3314 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h158)) h66 (Seeds.swap_last h0))
    (fun h67 => Seeds.unit6 (r2528 m) h99 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.six39 (r1284 m) (Seeds.swap_last (Seeds.swap_first h70)) h7 (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h14))
    (fun h71 => Seeds.unit61 (r2794 m) h181 (Seeds.swap_last h71) (Seeds.swap_first h63) h79 (Seeds.swap_first h14))

theorem t330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => t329 ctx m h0 h7 h14 h63 h79 h99 h158 h181)
    (fun h182 => ctx.cL20 (r1016 m) (Seeds.swap_last h121) h158 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL11 (r480 m) h14 (Seeds.swap_last h31) h99 (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h34 => Seeds.six49 (r1452 m) (Seeds.swap_first h160) h26 h63 (Seeds.swap_last (Seeds.swap_first h138)) h34 h79)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t331 ctx m h0 h7 h14 h26 h63 h79 h99 h121 h129 h138 h160)
    (fun h130 => Seeds.five40 (r2552 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h99) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => t332 ctx m h0 h7 h14 h26 h63 h79 h99 h121 h138 h160)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit6 (r2672 m) h160 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h141 => Seeds.five21 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h160) h141 (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit72 (r1398 m) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h63) h157 (Seeds.swap_first h0))
    (fun h158 => t330 ctx m h0 h7 h14 h26 h63 h79 h99 h121 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t333 ctx m h0 h7 h14 h26 h63 h79 h99 h121 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t335 (_ctx : Inputs G) (m : Model G) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.six8 (r1106 m) h67 (Seeds.swap_last h158) (Seeds.swap_last h83) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.six53 (r2888 m) (Seeds.swap_first h45) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h63)) h83 (Seeds.swap_first h26) (Seeds.swap_first h181) (Seeds.swap_last h67))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cL10 (r3314 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h158)) h66 (Seeds.swap_last h0))
    (fun h67 => t335 ctx m h14 h26 h63 h67 h83 h158 h181)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.six39 (r1284 m) (Seeds.swap_last (Seeds.swap_first h70)) h7 (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h14))
    (fun h71 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => t336 ctx m h0 h7 h14 h26 h63 h83 h99 h158 h181)
    (fun h182 => Seeds.five2 (r2424 m) (Seeds.swap_first h121) (Seeds.swap_first h63) h182 h158)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six85 (r2544 m) h66 (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h121)) h182 (Seeds.swap_first h42) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h130 => Seeds.five40 (r2552 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h99) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t338 ctx m h0 h7 h14 h26 h42 h63 h66 h99 h121 h160 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL16 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99) (Seeds.swap_last h66))
    (fun h46 => Seeds.unit73 (r3845 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h46) (Seeds.swap_first h7) h121 h26)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit61 (r2082 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h66)) h182 (Seeds.swap_last h99) h31)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => t339 ctx m h0 h7 h14 h26 h34 h63 h66 h83 h99 h121 h160 h182)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h67 : W67 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.six35 (r2654 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h83) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h0) (Seeds.swap_last h26))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit73 (r3845 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h46) (Seeds.swap_first h7) h121 h26)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h67 : W67 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => t341 ctx m h0 h7 h14 h26 h34 h67 h83 h99 h121 h182)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t340 ctx m h0 h7 h14 h26 h63 h66 h83 h99 h121 h160 h182)
    (fun h67 => t342 ctx m h0 h7 h14 h26 h67 h83 h99 h121 h160 h182)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit107 (r715 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h181)) h26 h14 (Seeds.swap_first h63))
    (fun h182 => t343 ctx m h0 h7 h14 h26 h63 h83 h99 h121 h160 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit72 (r1398 m) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h63) h157 (Seeds.swap_first h0))
    (fun h158 => t337 ctx m h0 h7 h14 h26 h63 h83 h99 h121 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t344 ctx m h0 h7 h14 h26 h63 h83 h99 h121 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t334 ctx m h0 h7 h14 h26 h63 h79 h99 h121)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h82 => ctx.cL20 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => t345 ctx m h0 h7 h14 h26 h63 h83 h99 h121)

theorem t347 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.six72 (r170 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h7) h79 h42 h141 h64 h26)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.six13 (r2930 m) (Seeds.swap_last h7) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h182)) h71 h126 (Seeds.swap_first h45))
    (fun h46 => Seeds.unit73 (r3845 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h46) (Seeds.swap_first h7) h121 h26)
    (fun h47 => Seeds.five36 (r176 m) h79 h0 h47 (Seeds.swap_first h121) (Seeds.swap_last h160))

theorem t348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL14 (r1850 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h141 => t347 ctx m h0 h7 h14 h26 h64 h71 h79 h99 h121 h126 h141 h160 h182)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit6 (r2528 m) h99 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => ctx.cL20 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => t348 ctx m h0 h7 h14 h26 h64 h71 h79 h99 h121 h126 h160 h182)

theorem t350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL20 (r1982 m) h182 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => ctx.cL20 (r1016 m) (Seeds.swap_last h121) h158 h182)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t349 ctx m h0 h7 h14 h26 h64 h79 h99 h121 h126 h160 h182)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t351 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.cL8 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h99) h42 (Seeds.swap_first h138))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit73 (r3845 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h46) (Seeds.swap_first h7) h121 h26)
    (fun h47 => Seeds.six85 m h99 h79 h7 h47 h129 h14 h26)

theorem t352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL5 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h129) h182)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => t351 ctx m h7 h14 h26 h34 h79 h99 h121 h129 h138 h182)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.six8 (r152 m) (Seeds.swap_first h157) (Seeds.swap_last h14) h182 (Seeds.swap_first h121) (Seeds.swap_last h129) h79)
    (fun h158 => ctx.cL20 (r1016 m) (Seeds.swap_last h121) h158 h182)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t352 ctx m h0 h7 h14 h26 h79 h99 h121 h129 h138 h160 h182)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => t353 ctx m h0 h7 h14 h26 h79 h99 h121 h129 h138 h182)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL14 (r1850 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h141 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t350 ctx m h0 h7 h14 h26 h64 h79 h99 h121 h126 h182)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t354 ctx m h0 h7 h14 h26 h64 h79 h99 h121 h129 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h64 : W64 m) (h83 : W83 m) (h99 : W99 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit92 (r629 m) h67 (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h99) (Seeds.swap_first h83) h0)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => ctx.cL20 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL16 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h83) (Seeds.swap_last h71) h0)

theorem t357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h64 : W64 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six37 (r1982 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) h182 (Seeds.swap_first h0))
    (fun h67 => Seeds.unit83 (r2133 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h182) (Seeds.swap_last h64) (Seeds.swap_last h83) (Seeds.swap_first h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => ctx.cL20 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL16 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h83) (Seeds.swap_last h71) h0)

theorem t358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.five13 (r3360 m) h83 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h121) (Seeds.swap_last h129))
    (fun h158 => ctx.cL20 (r1016 m) (Seeds.swap_last h121) h158 h182)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t357 ctx m h0 h14 h64 h83 h99 h121 h129 h160 h182)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t356 ctx m h0 h14 h64 h83 h99 h126 h182)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t358 ctx m h0 h14 h26 h64 h83 h99 h121 h129 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t355 ctx m h0 h7 h14 h26 h64 h79 h99 h121 h182)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t359 ctx m h0 h14 h26 h64 h83 h99 h121 h182)

theorem t361 (_ctx : Inputs G) (m : Model G) (h14 : W14 m) (h26 : W26 m) (h99 : W99 m) (h121 : W121 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.five37 (r2424 m) (Seeds.swap_first h121) h184 (Seeds.swap_last h26) h157 (Seeds.swap_last h14))
    (fun h158 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t360 ctx m h0 h7 h14 h26 h64 h99 h121 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => t361 ctx m h14 h26 h99 h121 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t346 ctx m h0 h7 h14 h26 h63 h99 h121)
    (fun h64 => t362 ctx m h0 h7 h14 h26 h64 h99 h121)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t363 ctx m h0 h7 h14 h26 h99 h121)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t364 ctx m h0 h7 h28 h99 h121)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem L47 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h99 : W99 m) (h121 : W121 m) : False :=
  t365 ctx m h0 h7 h14 h99 h121

theorem t366 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.five40 (r320 m) h97 (Seeds.swap_first h33) (Seeds.swap_last h25) h81 (Seeds.swap_first h126))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit60 (r2069 m) h139 h33 (Seeds.swap_first h99))
    (fun h100 => Seeds.five3 (r758 m) h44 h7 (Seeds.swap_first h123) h100)
    (fun h101 => Seeds.unit100 (r1191 m) (Seeds.swap_first h123) (Seeds.swap_last h101) h126 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h81 : W81 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t366 ctx m h7 h16 h25 h33 h44 h65 h81 h123 h126 h139)

theorem t368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h67 : W67 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five3 (r1442 m) h67 h79 h139 h33)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t367 ctx m h0 h7 h16 h25 h33 h44 h81 h123 h126 h139)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit6 (r1152 m) (Seeds.swap_last h139) h16 h83)

theorem t369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h67 : W67 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => t368 ctx m h0 h7 h16 h25 h33 h44 h67 h123 h126 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => Seeds.unit82 (r4862 m) (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_first h126) (Seeds.swap_first h67) (Seeds.swap_first h33) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.five41 (r2244 m) (Seeds.swap_first h33) h66 h126 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h67 => t369 ctx m h0 h7 h16 h25 h33 h44 h67 h123 h126)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit58 (r2982 m) (Seeds.swap_last h7) h16 h69 (Seeds.swap_last h44) h33)
    (fun h70 => Seeds.unit82 (r4807 m) h16 h33 h0 h70 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h25))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h97 : W97 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => Seeds.five40 (r1968 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h185) h142 h0 (Seeds.swap_last h97))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h123 : W123 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t371 ctx m h0 h7 h16 h28 h33 h44 h65 h97 h126 h185)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit6 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.five3 (r758 m) h44 h7 (Seeds.swap_first h123) h100)
    (fun h101 => ctx.cL3 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five3 (r920 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h44) (Seeds.swap_first h184))
    (fun h185 => t372 ctx m h0 h7 h16 h28 h33 h44 h65 h123 h126 h185)

theorem t374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit60 (r4226 m) (Seeds.swap_last h126) h28 h64)
    (fun h65 => t373 ctx m h0 h7 h16 h28 h33 h44 h65 h123 h126)

theorem t375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h44 : W44 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t370 ctx m h0 h7 h16 h25 h33 h44 h123 h126)
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => ctx.cL6 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7 h16)
    (fun h28 => t374 ctx m h0 h7 h16 h28 h33 h44 h123 h126)
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem t376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h44 : W44 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => t375 ctx m h0 h7 h16 h33 h44 h123 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.five3 (r3206 m) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t376 ctx m h0 h7 h16 h33 h44 h123)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.five3 (r2940 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)) h35)

theorem L263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h123 : W123 m) : False :=
  t377 ctx m h0 h7 h16 h44 h123

theorem L252 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h100 : W100 m) (h123 : W123 m) : False :=
  Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100))

theorem t378 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h64 : W64 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.six86 (r3662 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h64) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h25) (Seeds.swap_last h0))
    (fun h184 => Seeds.unit60 (r2097 m) h184 (Seeds.swap_first h25) (Seeds.swap_first h44))
    (fun h185 => Seeds.five5 (r120 m) h0 h7 h64 h128 h185)

theorem t379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h33 : W33 m) (h44 : W44 m) (h64 : W64 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => t378 ctx m h0 h7 h25 h33 h44 h64 h123 h128)
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit60 (r2103 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h44 : W44 m) (h64 : W64 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t379 ctx m h0 h7 h15 h25 h33 h44 h64 h123)
    (fun h34 => L263 ctx (r24 m) (Seeds.swap_last h0) h25 h34 h44 (Seeds.swap_first h123))
    (fun h35 => Seeds.unit6 (r2652 m) h35 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h44 : W44 m) (h64 : W64 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t380 ctx m h0 h7 h15 h25 h44 h64 h123)
    (fun h16 => L263 ctx m h0 h7 h16 h44 h123)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h44 : W44 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h123 => t381 ctx m h0 h7 h25 h44 h64 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L28 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h44 : W44 m) (h64 : W64 m) : False :=
  t382 ctx m h0 h7 h25 h44 h64

theorem L133 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h64 : W64 m) (h159 : W159 m) : False :=
  Seeds.five13 (r3326 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0))

theorem t383 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h141 : W141 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r512 m) h68 (Seeds.swap_last h79) (Seeds.swap_last h183))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit100 (r3828 m) (Seeds.swap_last (Seeds.swap_first h31)) h120 (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h82) h27)
    (fun h83 => Seeds.unit80 (r1532 m) (Seeds.swap_first h128) h183 (Seeds.swap_last h31) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h7))

theorem t384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.five7 (r2460 m) h183 (Seeds.swap_first h61) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => t383 ctx m h7 h27 h31 h68 h120 h128 h141 h183)
    (fun h142 => Seeds.five7 (r384 m) (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_last h142) (Seeds.swap_first h183) h161)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h128 : W128 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => t384 ctx m h0 h7 h15 h27 h31 h61 h68 h120 h128 h161 h183)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => L36 ctx (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL10 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h31)) h124 (Seeds.swap_first h7))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h128 : W128 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.five36 (r1230 m) (Seeds.swap_last h15) (Seeds.swap_last h157) (Seeds.swap_first h7) (Seeds.swap_last h183) (Seeds.swap_first h61))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit100 (r3702 m) (Seeds.swap_last (Seeds.swap_first h15)) h61 (Seeds.swap_first h128) (Seeds.swap_first h160) h7)
    (fun h161 => t385 ctx m h0 h7 h15 h27 h31 h61 h68 h128 h161 h183)

theorem t387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL12 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h127 (Seeds.swap_last h68))
    (fun h128 => t386 ctx m h0 h7 h15 h27 h31 h61 h68 h128 h183)
    (fun h129 => ctx.cL20 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h129 h31)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h68 : W68 m) (h97 : W97 m) (h120 : W120 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.six25 (r1574 m) (Seeds.swap_first h0) h27 (Seeds.swap_last (Seeds.swap_first h120)) h61 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit66 (r997 m) (Seeds.swap_first h44) (Seeds.swap_first h61) h183 (Seeds.swap_first h161))
    (fun h45 => Seeds.unit72 (r4205 m) (Seeds.swap_last h45) (Seeds.swap_last h61) h27 (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h161))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem t389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h68 : W68 m) (h97 : W97 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => t388 ctx m h0 h7 h27 h35 h61 h68 h97 h120 h161 h183)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => L36 ctx (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.five6 (r842 m) (Seeds.swap_first h0) h15 h124 (Seeds.swap_first h161) h68)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h68 : W68 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t389 ctx m h0 h7 h15 h27 h35 h61 h68 h97 h161 h183)
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h68 : W68 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.five36 (r1230 m) (Seeds.swap_last h15) (Seeds.swap_last h157) (Seeds.swap_first h7) (Seeds.swap_last h183) (Seeds.swap_first h61))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t390 ctx m h0 h7 h15 h27 h35 h61 h68 h161 h183)

theorem t392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h61 : W61 m) (h68 : W68 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t387 ctx m h0 h7 h15 h27 h31 h61 h68 h183)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => t391 ctx m h0 h7 h15 h27 h35 h61 h68 h183)

theorem t393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit80 (r3283 m) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_first h31) h83 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => L36 ctx (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit80 (r2684 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h61) h157 h100)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.five18 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h42) (Seeds.swap_first h100) h27)
    (fun h43 => Seeds.unit60 (r2099 m) h183 (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h46 => t393 ctx m h0 h7 h17 h27 h31 h46 h61 h68 h83 h100 h157 h183)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h100 : W100 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r512 m) h68 (Seeds.swap_last h79) (Seeds.swap_last h183))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit80 (r95 m) (Seeds.swap_first h100) (Seeds.swap_first h81) (Seeds.swap_last h157) (Seeds.swap_last h61) (Seeds.swap_first h17) (Seeds.swap_last h0))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t394 ctx m h0 h7 h17 h27 h31 h61 h68 h83 h100 h157 h183)

theorem t396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h100 : W100 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t395 ctx m h0 h7 h17 h27 h31 h61 h68 h100 h157 h183)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.five36 (r3794 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h183)) h7 (Seeds.swap_last h61))

theorem t397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h61 : W61 m) (h68 : W68 m) (h100 : W100 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t396 ctx m h0 h7 h17 h27 h31 h61 h68 h100 h183)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h61 : W61 m) (h68 : W68 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.six39 (r1286 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => t397 ctx m h0 h7 h17 h27 h61 h68 h100 h183)
    (fun h101 => Seeds.unit72 (r4264 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h61) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h68 : W68 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t392 ctx m h0 h7 h15 h27 h61 h68 h183)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => t398 ctx m h0 h7 h17 h27 h61 h68 h183)

theorem t400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h68 : W68 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t399 ctx m h0 h7 h27 h61 h68 h183)
    (fun h62 => L28 ctx (r126 m) h7 h0 h62 h68 h27)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.five13 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem L119 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h68 : W68 m) (h183 : W183 m) : False :=
  t400 ctx m h0 h7 h27 h68 h183

theorem t401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h127 : W127 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => L36 ctx (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.six65 (r2174 m) h157 h14 h7 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h79) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h27))
    (fun h125 => Seeds.five40 (r996 m) (Seeds.swap_last (Seeds.swap_first h0)) h125 h27 (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h185)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L280 ctx, L35 ctx, L36 ctx, L47 ctx, L263 ctx, L252 ctx, L28 ctx, L133 ctx, L119 ctx, t401 ctx⟩

end SevenDirections.Checked.B4
