import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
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
import FourLabels42

/-! Conditional deductions for the seven-point chord proof, block 15. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B14

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  ct1131 : ∀ m : Model G, W0 m → W11 m → W34 m → W44 m → W130 m → W159 m → False
  ct1139 : ∀ m : Model G, W0 m → W11 m → W15 m → W35 m → W44 m → W66 m → W130 m → W159 m → False
  ct1140 : ∀ m : Model G, W0 m → W11 m → W16 m → W35 m → W44 m → W79 m → W130 m → W159 m → False
  ct1141 : ∀ m : Model G, W0 m → W11 m → W16 m → W35 m → W44 m → W65 m → W66 m → W82 m → W130 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  ct1207 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → W157 m → False
  ct1218 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W64 m → W125 m → W158 m → False

theorem t1142 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => ctx.cL247 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_first h11) (Seeds.swap_last h44) h0 h16)
    (fun h63 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => ctx.ct1141 m h0 h11 h16 h35 h44 h65 h66 h82 h130)

theorem t1143 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => ctx.ct1140 m h0 h11 h16 h35 h44 h79 h130 h159)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => t1142 ctx m h0 h11 h16 h35 h44 h66 h82 h130 h159)
    (fun h83 => ctx.cL20 (r3122 m) (Seeds.swap_first h11) (Seeds.swap_last h83) (Seeds.swap_last h16))

theorem t1144 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r122 m) h13 h66)
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.ct1139 m h0 h11 h15 h35 h44 h66 h130 h159)
    (fun h16 => t1143 ctx m h0 h11 h16 h35 h44 h66 h130 h159)
    (fun h17 => ctx.cL20 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_first h11))

theorem t1145 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => ctx.cL243 (r3120 m) (Seeds.swap_first h11) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h44) h35)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => Seeds.six19 (r2966 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t1146 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h97 : W97 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.six66 (r2700 m) h35 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h28 => Seeds.six6 (r998 m) (Seeds.swap_first h13) (Seeds.swap_first h97) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h44))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1147 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h82 : W82 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.six1 (r1568 m) h96 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h13) h123 h82 h69)
    (fun h97 => t1146 ctx m h0 h11 h13 h35 h44 h69 h97 h123 h130 h159)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.five40 (r3392 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h101) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h13)))

theorem t1148 (_ctx : Inputs G) (m : Model G) (h11 : W11 m) (h35 : W35 m) (h69 : W69 m) (h83 : W83 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.six70 (r2556 m) (Seeds.swap_last (Seeds.swap_first h123)) h159 (Seeds.swap_last (Seeds.swap_first h11)) h83 (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h35))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.six11 (r1710 m) h159 (Seeds.swap_last h35) (Seeds.swap_last h83) h123 (Seeds.swap_last h130) h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1149 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.five40 (r368 m) (Seeds.swap_last h44) (Seeds.swap_first h11) (Seeds.swap_last h79) h35 (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => t1147 ctx m h0 h11 h13 h35 h44 h69 h82 h123 h130 h159)
    (fun h83 => t1148 ctx m h11 h35 h69 h83 h123 h130 h159)

theorem t1150 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t1145 ctx m h0 h11 h35 h44 h69 h120 h130 h159)
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => ctx.cL163 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35))
    (fun h123 => t1149 ctx m h0 h11 h13 h35 h44 h69 h123 h130 h159)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1151 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h60 : W60 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.five32 (r1800 m) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_first h79) h130 (Seeds.swap_first h159) h35)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => Seeds.six82 (r2330 m) h16 (Seeds.swap_last (Seeds.swap_first h82)) h60 (Seeds.swap_first h69) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h83 => ctx.cL20 (r3122 m) (Seeds.swap_first h11) (Seeds.swap_last h83) (Seeds.swap_last h16))

theorem t1152 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h96 : W96 m) (h123 : W123 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit60 (r1367 m) h123 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h79 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => Seeds.six49 (r1208 m) h65 (Seeds.swap_first h82) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h96) (Seeds.swap_first h130))
    (fun h83 => ctx.cL20 (r3122 m) (Seeds.swap_first h11) (Seeds.swap_last h83) (Seeds.swap_last h16))

theorem t1153 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h123 : W123 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t1152 ctx m h0 h11 h16 h35 h44 h65 h96 h123 h130 h139)
    (fun h97 => Seeds.unit100 (r225 m) h65 (Seeds.swap_last h130) h97 (Seeds.swap_last h44) (Seeds.swap_last h123))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit66 (r129 m) h101 h130 h123 (Seeds.swap_first h65))

theorem t1154 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.six19 (r2966 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => ctx.cL163 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35))
    (fun h123 => t1153 ctx m h0 h11 h16 h35 h44 h65 h123 h130 h139 h159)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1155 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.six24 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h69) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h11) (Seeds.swap_last h138))
    (fun h139 => t1154 ctx m h0 h11 h16 h35 h44 h65 h130 h139 h159)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1812 m) h11 (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1826 m) (Seeds.swap_last h11) (Seeds.swap_last h142) (Seeds.swap_last h44))
    (fun h143 => Seeds.unit66 (r489 m) h65 (Seeds.swap_first h143) (Seeds.swap_first h130) (Seeds.swap_first h69))

theorem t1156 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => t1151 ctx m h0 h11 h16 h35 h44 h60 h69 h130 h159)
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => ctx.cL247 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_first h11) (Seeds.swap_last h44) h0 h16)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => t1155 ctx m h0 h11 h16 h35 h44 h65 h69 h130 h159)

theorem t1157 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t1150 ctx m h0 h11 h13 h35 h44 h69 h130 h159)
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL14 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => t1156 ctx m h0 h11 h16 h35 h44 h69 h130 h159)
    (fun h17 => ctx.cL20 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_first h11))

theorem t1158 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h35 : W35 m) (h44 : W44 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => t1144 ctx m h0 h11 h35 h44 h66 h130 h159)
    (fun h67 => Seeds.five21 (r2232 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) h44 h11)
    (fun h68 => ctx.cL6 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0) (Seeds.swap_last h11))
    (fun h69 => t1157 ctx m h0 h11 h35 h44 h69 h130 h159)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1159 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h44 : W44 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five20 (r2238 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) h44 h11)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit73 (r1865 m) (Seeds.swap_last h11) (Seeds.swap_first h0) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.ct1131 m h0 h11 h34 h44 h130 h159)
    (fun h35 => t1158 ctx m h0 h11 h35 h44 h130 h159)

theorem L143 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h44 : W44 m) (h130 : W130 m) (h159 : W159 m) : False :=
  t1159 ctx m h0 h11 h44 h130 h159

theorem t1160 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h81 : W81 m) (h123 : W123 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.six62 (r24 m) h139 h184 h25 h81 h14 h126)
    (fun h140 => ctx.cL15 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h184 h140 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h70 : W70 m) (h81 : W81 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => t1160 ctx m h7 h14 h25 h81 h123 h126 h184)
    (fun h185 => ctx.cL66 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t1162 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => t1161 ctx m h0 h7 h14 h25 h33 h70 h81 h123 h126)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1163 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit100 (r3108 m) (Seeds.swap_last (Seeds.swap_first h25)) h126 (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h81) h33)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t1162 ctx m h0 h7 h14 h25 h33 h65 h70 h81 h126)

theorem t1164 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch21 m
    (fun h126 => t1163 ctx m h0 h7 h14 h25 h33 h70 h81 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1165 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.six52 (r878 m) (Seeds.swap_last h70) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h98) h126 (Seeds.swap_first h0) h140)
    (fun h43 => Seeds.six17 (r888 m) (Seeds.swap_first h0) h70 h140 (Seeds.swap_first h43) (Seeds.swap_last h98) h81 h14)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL7 (r246 m) h25 (Seeds.swap_last h0) h35 h47 (Seeds.swap_first h81))

theorem t1166 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => t1165 ctx m h0 h7 h14 h25 h35 h70 h81 h98 h126 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1167 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => t1166 ctx m h0 h7 h14 h25 h35 h62 h70 h81 h98 h126)
    (fun h127 => Seeds.five0 (r1166 m) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1168 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h70 : W70 m) (h98 : W98 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six52 m h127 h35 h98 h184 h0 h14 h25)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1169 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t1168 ctx m h0 h7 h14 h25 h35 h70 h98 h138 h184)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL15 (r1112 m) h122 (Seeds.swap_last h140) (Seeds.swap_last h184) (Seeds.swap_first h62))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1170 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => t1169 ctx m h0 h7 h14 h25 h35 h62 h70 h81 h98 h122 h184)
    (fun h123 => ctx.cL247 (r168 m) (Seeds.swap_last h7) h62 h70 (Seeds.swap_last h123) h184)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1171 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t1167 ctx m h0 h7 h14 h25 h35 h62 h70 h81 h98 h183)
    (fun h184 => t1170 ctx m h0 h7 h14 h25 h35 h62 h70 h81 h98 h184)
    (fun h185 => ctx.cL20 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h62)

theorem t1172 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => t1171 ctx m h0 h7 h14 h25 h35 h62 h70 h81 h98)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1173 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.five2 (r2912 m) (Seeds.swap_first h81) (Seeds.swap_first h97) h42 (Seeds.swap_first h138))
    (fun h43 => ctx.cL195 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h46 => Seeds.unit92 (r1398 m) (Seeds.swap_last h46) (Seeds.swap_first h97) (Seeds.swap_first h81) (Seeds.swap_last h35) h25 h138)
    (fun h47 => ctx.cL7 (r246 m) h25 (Seeds.swap_last h0) h35 h47 (Seeds.swap_first h81))

theorem t1174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t1173 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h97 h123 h138)
    (fun h139 => ctx.cL12 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) h184 (Seeds.swap_last h139))
    (fun h140 => ctx.cL20 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h184 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1175 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => t1160 ctx m h7 h14 h25 h81 h123 h126 h184)
    (fun h127 => t1174 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h97 h123 h127 h184)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1176 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t1168 ctx m h0 h7 h14 h25 h35 h70 h98 h138 h184)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => ctx.cL20 (r2456 m) (Seeds.swap_last (Seeds.swap_first h123)) h184 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1177 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h123 : W123 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => t1175 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h97 h123 h184)
    (fun h98 => t1176 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h98 h123 h184)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1178 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.six79 (r3194 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h25) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)) h185 (Seeds.swap_last (Seeds.swap_first h98)) h42 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h43 => ctx.cL195 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL7 (r246 m) h25 (Seeds.swap_last h0) h35 h47 (Seeds.swap_first h81))

theorem t1179 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => t1178 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h98 h123 h126 h140 h185)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1180 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.five0 (r194 m) (Seeds.swap_last h42) h25 (Seeds.swap_last (Seeds.swap_first h138)) h123)
    (fun h43 => ctx.cL195 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h46 => Seeds.unit59 (r3222 m) (Seeds.swap_last h35) (Seeds.swap_first h81) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h138))
    (fun h47 => ctx.cL7 (r246 m) h25 (Seeds.swap_last h0) h35 h47 (Seeds.swap_first h81))

theorem t1181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.six4 (r1110 m) (Seeds.swap_last h140) h127 (Seeds.swap_last h35) (Seeds.swap_last h98) (Seeds.swap_first h42) (Seeds.swap_first h0) h14)
    (fun h43 => ctx.cL195 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL115 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL7 (r246 m) h25 (Seeds.swap_last h0) h35 h47 (Seeds.swap_first h81))

theorem t1182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => t1180 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h123 h138)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => t1181 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h98 h123 h127 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => t1179 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h98 h123 h126 h185)
    (fun h127 => t1182 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h98 h123 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit82 (r4462 m) (Seeds.swap_first h81) (Seeds.swap_first h65) (Seeds.swap_last h97) (Seeds.swap_first h70) (Seeds.swap_first h185) h25)
    (fun h98 => t1183 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h98 h123 h185)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t1177 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h123 h184)
    (fun h185 => t1184 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h123 h185)

theorem t1186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL6 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0) h35)
    (fun h123 => t1185 ctx m h0 h7 h14 h25 h35 h65 h70 h81 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1187 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t1172 ctx m h0 h7 h14 h25 h35 h62 h70 h81)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t1186 ctx m h0 h7 h14 h25 h35 h65 h70 h81)

theorem t1188 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t1164 ctx m h0 h7 h14 h25 h33 h70 h81)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t1187 ctx m h0 h7 h14 h25 h35 h70 h81)

theorem L22 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h70 : W70 m) (h81 : W81 m) : False :=
  t1188 ctx m h0 h7 h14 h25 h70 h81

theorem t1189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h46 : W46 m) (h64 : W64 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => Seeds.five32 (r396 m) (Seeds.swap_last h7) (Seeds.swap_first h64) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h157)) h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => L143 ctx (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_first h130) h7 (Seeds.swap_first h125))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h64 : W64 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1189 ctx m h0 h7 h14 h31 h46 h64 h125 h157)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.six8 (r3630 m) (Seeds.swap_last h125) (Seeds.swap_first h46) h0 h64 h7 (Seeds.swap_first h35))

theorem t1191 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six1 (r132 m) (Seeds.swap_last h157) (Seeds.swap_last h125) h0 h79 h31 h26)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h35 => Seeds.unit60 (r2088 m) (Seeds.swap_last h125) h35 h47)

theorem t1192 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1191 ctx m h0 h7 h14 h26 h47 h64 h79 h125 h157)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit72 (r682 m) h82 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h138) h26 (Seeds.swap_last h14))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1193 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => t1190 ctx m h0 h7 h14 h46 h64 h125 h157)
    (fun h47 => t1192 ctx m h0 h7 h14 h26 h47 h64 h125 h138 h157)

theorem t1194 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => Seeds.five40 (r542 m) (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_last h14) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six11 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h141) (Seeds.swap_first h69) h26 (Seeds.swap_last h7) (Seeds.swap_first h64))
    (fun h70 => ctx.cL66 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) h64 (Seeds.swap_first h7))
    (fun h71 => ctx.cL12 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t1195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.five32 (r3422 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h0))
    (fun h83 => t1194 ctx m h0 h7 h14 h26 h34 h64 h83 h125 h127 h141 h157)

theorem t1196 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h125 : W125 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six76 (r396 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h35) h26 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h66) h0 (Seeds.swap_last (Seeds.swap_first h157)) h79 (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.six85 (r3062 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_first h141))
    (fun h83 => Seeds.six14 (r36 m) h141 h66 (Seeds.swap_first h83) h26 h64 h7 h14)

theorem t1197 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => t1196 ctx m h0 h7 h14 h26 h35 h64 h66 h125 h141 h157)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six11 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h141) (Seeds.swap_first h69) h26 (Seeds.swap_last h7) (Seeds.swap_first h64))
    (fun h70 => ctx.cL66 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) h64 (Seeds.swap_first h7))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1198 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five32 (r396 m) (Seeds.swap_last h7) (Seeds.swap_first h64) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h157)) h127)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => t1195 ctx m h0 h7 h14 h26 h34 h64 h125 h127 h141 h157)
    (fun h35 => t1197 ctx m h0 h7 h14 h26 h35 h64 h125 h127 h141 h157)

theorem t1199 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six76 (r2886 m) h14 (Seeds.swap_last h184) (Seeds.swap_first h79) (Seeds.swap_last h0) (Seeds.swap_first h157) (Seeds.swap_first h141) h66 (Seeds.swap_first h26) (Seeds.swap_first h125))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit72 (r693 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h26) (Seeds.swap_last h66))
    (fun h83 => Seeds.six14 (r1710 m) h98 (Seeds.swap_first h7) (Seeds.swap_last h83) (Seeds.swap_last h130) (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_last h64))

theorem t1200 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h67 : W67 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six29 (r542 m) h98 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h67) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.six85 (r3062 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_first h141))
    (fun h83 => Seeds.six11 (r2702 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) h184 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h98))

theorem t1201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.six25 (r3000 m) (Seeds.swap_first h42) h34 (Seeds.swap_first h157) (Seeds.swap_last h98) (Seeds.swap_first h26) (Seeds.swap_first h0))
    (fun h35 => t1200 ctx m h7 h14 h26 h35 h64 h67 h98 h125 h141 h184)

theorem t1202 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h67 : W67 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t1201 ctx m h0 h7 h14 h26 h42 h64 h67 h98 h125 h141 h157 h184)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit100 (r2995 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h125) h14)
    (fun h47 => Seeds.five21 (r2186 m) (Seeds.swap_first h67) (Seeds.swap_last h130) (Seeds.swap_last h125) h7 (Seeds.swap_first h47))

theorem t1203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t1199 ctx m h0 h7 h14 h26 h64 h66 h98 h125 h130 h141 h157 h184)
    (fun h67 => t1202 ctx m h0 h7 h14 h26 h64 h67 h98 h125 h130 h141 h157 h184)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six11 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h141) (Seeds.swap_first h69) h26 (Seeds.swap_last h7) (Seeds.swap_first h64))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t1204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => L143 ctx (r302 m) h96 (Seeds.swap_first h64) (Seeds.swap_last h0) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t1203 ctx m h0 h7 h14 h26 h64 h98 h125 h130 h141 h157 h184)
    (fun h99 => Seeds.unit100 (r3719 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h26))
    (fun h100 => L143 ctx (r4032 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1205 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.six24 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h130) (Seeds.swap_first h180))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t1204 ctx m h0 h7 h14 h26 h64 h125 h130 h141 h157 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => t1198 ctx m h0 h7 h14 h26 h64 h125 h127 h141 h157)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => t1205 ctx m h0 h7 h14 h26 h64 h125 h130 h141 h157)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1207 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => t1193 ctx m h0 h7 h14 h26 h64 h125 h138 h157)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit66 (r1861 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h140))
    (fun h141 => t1206 ctx m h0 h7 h14 h26 h64 h125 h141 h157)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1208 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h141 : W141 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six70 (r252 m) (Seeds.swap_last h26) h31 h125 h184 h99 (Seeds.swap_last h79) h14)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.six85 (r252 m) (Seeds.swap_first h82) h7 (Seeds.swap_last h0) h64 h158 (Seeds.swap_last h26) h66)
    (fun h83 => Seeds.six14 (r36 m) h141 h66 (Seeds.swap_first h83) h26 h64 h7 h14)

theorem t1209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.six33 (r62 m) h7 (Seeds.swap_last h158) h26 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h66) (Seeds.swap_first h141) h42)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t1208 ctx m h0 h7 h14 h26 h31 h64 h66 h99 h125 h141 h158 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL47 (r84 m) (Seeds.swap_last h42) h14 h31 (Seeds.swap_first h64) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t1209 ctx m h0 h7 h14 h26 h31 h42 h64 h66 h99 h125 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h99 : W99 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t1210 ctx m h0 h7 h14 h26 h31 h42 h64 h66 h99 h125 h158)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => ctx.cL12 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h99) (Seeds.swap_last h70))
    (fun h71 => ctx.cL47 (r62 m) h42 h26 h7 (Seeds.swap_first h71) (Seeds.swap_last h158))

theorem t1212 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.five21 (r2000 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.six5 (r2958 m) (Seeds.swap_last h31) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h99) h47)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1213 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h99 : W99 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t1211 ctx m h0 h7 h14 h26 h31 h42 h64 h99 h125 h158)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL14 (r480 m) h14 (Seeds.swap_last h31) h45 h99)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t1212 ctx m h7 h14 h26 h31 h47 h64 h99 h125)

theorem t1214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h70 : W70 m) (h101 : W101 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL165 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h7) (Seeds.swap_last h26))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five21 (r4158 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h125) (Seeds.swap_last h7))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h101 : W101 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t1214 ctx m h0 h7 h14 h26 h31 h70 h101 h125 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.six5 (r198 m) (Seeds.swap_last h141) h7 (Seeds.swap_first h101) (Seeds.swap_last h26) h79 (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h79 : W79 m) (h101 : W101 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.five24 (r3800 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL14 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h64))
    (fun h70 => t1215 ctx m h0 h7 h14 h26 h31 h70 h79 h101 h125 h158)
    (fun h71 => ctx.cL16 (r3968 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h64) (Seeds.swap_last h0))

theorem t1217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h101 : W101 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1216 ctx m h0 h7 h14 h26 h31 h64 h79 h101 h125 h158)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit6 (r2004 m) (Seeds.swap_last h82) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL14 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h99 => t1213 ctx m h0 h7 h14 h26 h31 h64 h99 h125 h158)
    (fun h100 => Seeds.six8 (r4136 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h101 => t1217 ctx m h0 h7 h14 h26 h31 h64 h101 h125 h158)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L143 ctx, L22 ctx, t1207 ctx, t1218 ctx⟩

end SevenDirections.Checked.B14
