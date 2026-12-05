import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
import FourLabels07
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
import FourLabels40
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 16. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B15

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  ct1207 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → W157 m → False
  ct1218 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W64 m → W125 m → W158 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  ct1298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W81 m → False

theorem t1219 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h99 : W99 m) (h125 : W125 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit107 (r610 m) h126 h125 (Seeds.swap_last h67) (Seeds.swap_last h42) h64)
    (fun h127 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL243 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h42) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h130 => Seeds.unit100 (r3719 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h26))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h82 : W82 m) (h99 : W99 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.six85 (r252 m) (Seeds.swap_first h82) h7 (Seeds.swap_last h0) h64 h158 (Seeds.swap_last h26) h66)
    (fun h67 => t1219 ctx m h0 h7 h14 h26 h42 h64 h67 h82 h99 h125 h139 h184)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1221 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h82 : W82 m) (h99 : W99 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t1220 ctx m h0 h7 h14 h26 h35 h42 h64 h82 h99 h125 h139 h158 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1222 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h82 : W82 m) (h125 : W125 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL14 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h99 => t1221 ctx m h0 h7 h14 h26 h35 h42 h64 h82 h99 h125 h139 h158)
    (fun h100 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h101 => Seeds.unit6 (r2004 m) (Seeds.swap_last h82) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h82 : W82 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t1222 ctx m h0 h7 h14 h26 h35 h42 h64 h82 h125 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.six85 (r3062 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1224 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h64 : W64 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL195 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL247 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1225 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t1224 ctx m h7 h14 h42 h64 h158 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.six70 (r4128 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL14 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h99 => t1225 ctx m h7 h14 h26 h35 h42 h64 h83 h99 h125 h158)
    (fun h100 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit107 (r672 m) (Seeds.swap_first h125) (Seeds.swap_last h158) h0 h79 h35)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t1223 ctx m h0 h7 h14 h26 h35 h42 h64 h82 h125 h158)
    (fun h83 => t1226 ctx m h0 h7 h14 h26 h35 h42 h64 h83 h125 h158)

theorem t1228 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h64 : W64 m) (h70 : W70 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit107 (r672 m) (Seeds.swap_first h125) (Seeds.swap_last h158) h0 h79 h35)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))

theorem t1229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.six11 (r2930 m) (Seeds.swap_last h0) h66 h138 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h7))
    (fun h67 => Seeds.five13 (r272 m) h67 (Seeds.swap_last h26) h35 (Seeds.swap_first h45) (Seeds.swap_first h158))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit66 (r55 m) (Seeds.swap_first h69) h138 (Seeds.swap_last h158) h35)
    (fun h70 => t1228 ctx m h0 h7 h14 h35 h64 h70 h125 h158)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1230 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h125 : W125 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.six14 (r36 m) h141 h66 (Seeds.swap_first h83) h26 h64 h7 h14)
    (fun h67 => Seeds.five13 (r272 m) h67 (Seeds.swap_last h26) h35 (Seeds.swap_first h45) (Seeds.swap_first h158))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six11 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h141) (Seeds.swap_first h69) h26 (Seeds.swap_last h7) (Seeds.swap_first h64))
    (fun h70 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h125 : W125 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit107 (r672 m) (Seeds.swap_first h125) (Seeds.swap_last h158) h0 h79 h35)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.six85 (r3062 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_first h141))
    (fun h83 => t1230 ctx m h7 h14 h26 h35 h45 h64 h83 h125 h141 h158)

theorem t1232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t1229 ctx m h0 h7 h14 h26 h35 h45 h64 h125 h138 h158)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t1231 ctx m h0 h7 h14 h26 h35 h45 h64 h125 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t1227 ctx m h0 h7 h14 h26 h35 h42 h64 h125 h158)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t1232 ctx m h0 h7 h14 h26 h35 h45 h64 h125 h158)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t1234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct1218 m h0 h7 h14 h26 h31 h64 h125 h158)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t1233 ctx m h0 h7 h14 h26 h35 h64 h125 h158)

theorem t1235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => ctx.ct1207 m h0 h7 h14 h26 h64 h125 h157)
    (fun h158 => t1234 ctx m h0 h7 h14 h26 h64 h125 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.five40 (r1836 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h64 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem L276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) : False :=
  t1235 ctx m h0 h7 h14 h26 h64 h125

theorem t1236 (_ctx : Inputs G) (m : Model G) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h97 : W97 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h181 => Seeds.unit100 (r2997 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h14))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit61 (r633 m) (Seeds.swap_first h27) h97 (Seeds.swap_last h31) (Seeds.swap_first h158) h185)

theorem t1237 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL66 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h66) h14)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL70 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h69 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h97))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => t1236 ctx m h14 h27 h31 h71 h82 h97 h125 h158)

theorem t1238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.five21 (r3924 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h124) h0)
    (fun h125 => t1237 ctx m h7 h14 h27 h31 h47 h82 h97 h125 h158)

theorem t1239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h82 : W82 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit82 (r4860 m) h0 (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_first h127) (Seeds.swap_first h31) (Seeds.swap_last h82))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL8 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit82 (r4831 m) h14 h31 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h27))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1240 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h181 => Seeds.unit100 (r2997 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h14))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.five40 (r996 m) (Seeds.swap_last (Seeds.swap_first h0)) h125 h27 (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t1241 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h99 : W99 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL165 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h71))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h125 => t1240 ctx m h0 h14 h27 h31 h71 h82 h99 h125)

theorem t1242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) (h99 : W99 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t1239 ctx m h0 h14 h27 h31 h47 h66 h82)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => t1241 ctx m h0 h7 h14 h27 h31 h71 h82 h99 h158)

theorem t1243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t1238 ctx m h0 h7 h14 h27 h31 h47 h82 h97 h158)
    (fun h98 => Seeds.six24 (r966 m) h27 h98 (Seeds.swap_first h31) h82 h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h99 => t1242 ctx m h0 h7 h14 h27 h31 h47 h82 h99 h158)
    (fun h100 => ctx.cL16 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27) (Seeds.swap_last h7))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h82 : W82 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h158 => t1243 ctx m h0 h7 h14 h27 h31 h47 h82 h158)
    (fun h159 => Seeds.five2 (r3678 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h82 : W82 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1244 ctx m h0 h7 h14 h27 h31 h47 h82)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem L298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h82 : W82 m) : False :=
  t1245 ctx m h0 h7 h14 h27 h47 h82

theorem t1246 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1247 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.five13 (r492 m) h14 (Seeds.swap_last h97) (Seeds.swap_first h70) (Seeds.swap_first h65) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.five20 (r3914 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h124) h0)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.six66 (r2664 m) h184 h65 (Seeds.swap_last h124) (Seeds.swap_first h27) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h138))
    (fun h185 => Seeds.unit61 (r633 m) (Seeds.swap_first h27) h97 (Seeds.swap_last h31) (Seeds.swap_first h158) h185)

theorem t1248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t1247 ctx m h0 h14 h27 h31 h65 h70 h97 h124 h127 h138 h158)
    (fun h139 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h97 : W97 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => t1248 ctx m h0 h7 h14 h27 h31 h65 h70 h97 h124 h127 h158)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL14 (r1010 m) (Seeds.swap_last h27) h158 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h97 : W97 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL143 (r1692 m) h69 h0 (Seeds.swap_last h124) h97 (Seeds.swap_first h158))
    (fun h70 => t1249 ctx m h0 h7 h14 h27 h31 h65 h70 h97 h124 h158)
    (fun h71 => ctx.cL143 (r3968 m) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_first h158) (Seeds.swap_last h0) (Seeds.swap_last h124))

theorem t1251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h97 : W97 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => t1246 ctx m h0 h7 h14 h31 h65 h120 h158)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t1250 ctx m h0 h7 h14 h27 h31 h65 h97 h124 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.six49 (r3072 m) (Seeds.swap_last h66) (Seeds.swap_last h127) (Seeds.swap_first h124) h101 (Seeds.swap_first h14) (Seeds.swap_last h27))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit82 (r4831 m) h14 h31 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h27))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2953 m) (Seeds.swap_last h120) (Seeds.swap_last h66) (Seeds.swap_last h31) (Seeds.swap_last h27))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t1252 ctx m h0 h7 h14 h27 h31 h65 h66 h101 h124 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h79 : W79 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r199 m) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h181) h65)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => t1254 ctx m h0 h7 h14 h27 h65 h79 h158 h181)
    (fun h182 => ctx.cL24 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five13 (r1440 m) (Seeds.swap_first h7) h69 h79 h184 h101)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h101 : W101 m) (h124 : W124 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit66 (r271 m) (Seeds.swap_first h45) (Seeds.swap_first h127) h184 h101)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL14 (r1010 m) (Seeds.swap_last h27) h158 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h101 : W101 m) (h124 : W124 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.six6 (r78 m) (Seeds.swap_first h101) h124 h7 h43 h27 h158 h65)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t1256 ctx m h0 h7 h14 h27 h31 h45 h65 h101 h124 h158 h184)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1258 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t1257 ctx m h0 h7 h14 h27 h31 h65 h101 h124 h158 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1259 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t1258 ctx m h0 h7 h14 h27 h31 h65 h69 h82 h101 h124 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1255 ctx m h0 h7 h14 h27 h65 h69 h79 h101 h158)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five17 (r1250 m) h158 h27 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t1259 ctx m h0 h7 h14 h27 h31 h65 h69 h82 h101 h158)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t1253 ctx m h0 h7 h14 h27 h31 h65 h66 h101 h158)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t1260 ctx m h0 h7 h14 h27 h31 h65 h69 h101 h158)
    (fun h70 => ctx.cL8 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h101) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit6 (r3444 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t1262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t1251 ctx m h0 h7 h14 h27 h31 h65 h97 h158)
    (fun h98 => ctx.cL14 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) h98 h158)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1250 m) h158 h27 (Seeds.swap_first h100))
    (fun h101 => t1261 ctx m h0 h7 h14 h27 h31 h65 h101 h158)

theorem t1263 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L298 ctx (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) h127 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t1264 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t1263 ctx m h7 h14 h35 h65 h120 h127 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => t1264 ctx m h7 h14 h35 h65 h120 h127 h158)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL195 (r1982 m) h182 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1266 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r1742 m) h180 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h181 => ctx.cL20 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h182 => t1265 ctx m h0 h7 h14 h27 h35 h65 h120 h158 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL12 (r3986 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h184)) h120)
    (fun h185 => ctx.cL14 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))

theorem t1267 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h124 : W124 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.six11 (r1008 m) (Seeds.swap_first h96) (Seeds.swap_last h184) h14 (Seeds.swap_last h27) h158 (Seeds.swap_last h35))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL14 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) h98 h158)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1250 m) h158 h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.six6 (r78 m) (Seeds.swap_first h101) h124 h7 h43 h27 h158 h65)

theorem t1268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h79 : W79 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit107 (r1377 m) h184 (Seeds.swap_first h66) h138 (Seeds.swap_last h27) (Seeds.swap_first h14))
    (fun h67 => ctx.cL16 (r2700 m) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit66 (r55 m) (Seeds.swap_first h69) h138 (Seeds.swap_last h158) h35)
    (fun h70 => Seeds.five21 (r392 m) h79 h70 h0 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1268 ctx m h0 h14 h27 h35 h79 h124 h138 h158 h184)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five36 (r2238 m) h35 h65 (Seeds.swap_first h158) h81 (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h82 => Seeds.unit73 (r2704 m) h35 (Seeds.swap_last h0) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t1270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => t1267 ctx m h7 h14 h27 h35 h43 h65 h124 h158 h184)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t1269 ctx m h0 h7 h14 h27 h35 h45 h65 h124 h138 h158 h184)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1271 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit83 (r1389 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h185)) h158 (Seeds.swap_last h27) (Seeds.swap_last h35) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => L276 ctx (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) h138 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h35)) h96)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1272 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t1271 ctx m h7 h14 h27 h35 h65 h96 h124 h138 h158 h185)
    (fun h97 => Seeds.unit83 (r2804 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h14) (Seeds.swap_last h35) (Seeds.swap_first h27) h158 h97)
    (fun h98 => ctx.cL14 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) h98 h158)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1250 m) h158 h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit74 (r3540 m) (Seeds.swap_first h138) (Seeds.swap_last h158) h180 h35)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL20 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t1270 ctx m h0 h7 h14 h27 h35 h65 h124 h138 h158 h184)
    (fun h185 => t1272 ctx m h7 h14 h27 h35 h65 h124 h138 h158 h185)

theorem t1274 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h82 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t1275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => t1274 ctx m h0 h7 h14 h27 h35 h43 h65 h139)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t1273 ctx m h0 h7 h14 h27 h35 h65 h124 h138 h158)
    (fun h139 => t1275 ctx m h0 h7 h14 h27 h35 h65 h124 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => t1266 ctx m h0 h7 h14 h27 h35 h65 h120 h158)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t1276 ctx m h0 h7 h14 h27 h35 h65 h124 h158)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1262 ctx m h0 h7 h14 h27 h31 h65 h158)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t1277 ctx m h0 h7 h14 h27 h35 h65 h158)

theorem L281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h158 : W158 m) : False :=
  t1278 ctx m h0 h7 h14 h27 h65 h158

theorem t1279 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.six40 (r966 m) h7 (Seeds.swap_last h122) (Seeds.swap_last h34) (Seeds.swap_first h129) (Seeds.swap_last h62) h14 h27 (Seeds.swap_first h42))
    (fun h43 => Seeds.six87 (r198 m) h122 h62 h81 h7 (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h43) h98 (Seeds.swap_last h14))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL74 (r2912 m) (Seeds.swap_first h62) (Seeds.swap_first h81) (Seeds.swap_first h45) h67 (Seeds.swap_last h14))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r128 m) h7 (Seeds.swap_last h14) h67 h27 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1279 ctx m h7 h14 h27 h34 h62 h67 h81 h98 h122 h129 h161)
    (fun h130 => ctx.cL15 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) h161 h130 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => t1280 ctx m h0 h7 h14 h27 h34 h62 h67 h81 h98 h122 h161)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem t1282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t1281 ctx m h0 h7 h14 h27 h34 h62 h67 h81 h98 h161)

theorem t1283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => t1282 ctx m h0 h7 h14 h27 h34 h62 h67 h81 h98)
    (fun h99 => ctx.cL14 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) h81 h99)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t1284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.six11 (r1616 m) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h0))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.five7 (r1614 m) h124 (Seeds.swap_first h7) h161 (Seeds.swap_first h42) (Seeds.swap_last h34))
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem t1285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h81 : W81 m) (h140 : W140 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem t1286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL143 (r420 m) h97 (Seeds.swap_first h27) (Seeds.swap_last h7) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t1285 ctx m h0 h7 h27 h65 h81 h140 h161 h182)
    (fun h183 => Seeds.unit74 (r4273 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h67)) h7)
    (fun h184 => ctx.cL145 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h184) (Seeds.swap_first h45))
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t1287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => ctx.cK63 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t1286 ctx m h0 h7 h14 h27 h34 h45 h65 h67 h81 h97 h140 h161)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t1284 ctx m h0 h7 h27 h34 h42 h65 h67 h81 h161)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t1287 ctx m h0 h7 h14 h27 h34 h45 h65 h67 h81 h97 h161)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit74 (r2834 m) (Seeds.swap_first h157) (Seeds.swap_last h34) (Seeds.swap_first h97) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t1288 ctx m h0 h7 h14 h27 h34 h65 h67 h81 h97 h161)

theorem t1290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r128 m) h7 (Seeds.swap_last h14) h67 h27 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six49 (r1464 m) h157 h98 h81 h129 (Seeds.swap_first h27) (Seeds.swap_last h14))
    (fun h130 => ctx.cL143 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h157) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.six72 (r1208 m) (Seeds.swap_last (Seeds.swap_first h184)) h34 (Seeds.swap_last (Seeds.swap_first h42)) h27 (Seeds.swap_first h98) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h43 => Seeds.unit66 (r991 m) (Seeds.swap_first h43) (Seeds.swap_first h67) h184 h161)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL145 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h184) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit74 (r4273 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h67)) h7)
    (fun h184 => t1291 ctx m h0 h7 h14 h27 h34 h67 h81 h98 h161 h184)
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t1293 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit74 (r4273 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h67)) h7)
    (fun h184 => Seeds.unit66 (r991 m) (Seeds.swap_first h43) (Seeds.swap_first h67) h184 h161)
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t1294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => t1293 ctx m h0 h7 h14 h27 h34 h43 h67 h81 h98 h130 h161)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.six62 (r1646 m) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h98)) h130 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h7) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r128 m) h7 (Seeds.swap_last h14) h67 h27 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1292 ctx m h0 h7 h14 h27 h34 h67 h81 h98 h129 h161)
    (fun h130 => t1294 ctx m h0 h7 h14 h27 h34 h65 h67 h81 h98 h130 h161)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t1290 ctx m h0 h7 h14 h27 h65 h67 h81 h98 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t1295 ctx m h0 h7 h14 h27 h34 h65 h67 h81 h98 h161)

theorem t1297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1289 ctx m h0 h7 h14 h27 h34 h65 h67 h81 h97)
    (fun h98 => t1296 ctx m h0 h7 h14 h27 h34 h65 h67 h81 h98)
    (fun h99 => ctx.cL14 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) h81 h99)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t1298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t1283 ctx m h0 h7 h14 h27 h34 h62 h67 h81)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t1297 ctx m h0 h7 h14 h27 h34 h65 h67 h81)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L276 ctx, L298 ctx, L281 ctx, t1298 ctx⟩

end SevenDirections.Checked.B15
