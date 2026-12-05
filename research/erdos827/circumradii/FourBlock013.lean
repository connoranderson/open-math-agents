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
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 14. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B13

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  ct1053 : ∀ m : Model G, W0 m → W8 m → W13 m → W44 m → W70 m → W81 m → W138 m → False
  ct1061 : ∀ m : Model G, W0 m → W8 m → W13 m → W44 m → W61 m → W70 m → W83 m → W123 m → W138 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  ct1131 : ∀ m : Model G, W0 m → W11 m → W34 m → W44 m → W130 m → W159 m → False
  ct1139 : ∀ m : Model G, W0 m → W11 m → W15 m → W35 m → W44 m → W66 m → W130 m → W159 m → False
  ct1140 : ∀ m : Model G, W0 m → W11 m → W16 m → W35 m → W44 m → W79 m → W130 m → W159 m → False
  ct1141 : ∀ m : Model G, W0 m → W11 m → W16 m → W35 m → W44 m → W65 m → W66 m → W82 m → W130 m → False

theorem t1062 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h124 : W124 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit52 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h183) h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit83 (r3503 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) h83 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit60 (r2042 m) h61 h44 h160)
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t1063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t1062 ctx m h0 h8 h44 h61 h70 h83 h97 h124 h138 h183)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.six35 (r74 m) h61 h33 (Seeds.swap_last h138) (Seeds.swap_first h131) h44 (Seeds.swap_first h100) (Seeds.swap_first h70))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r1105 m) h31 (Seeds.swap_first h183) (Seeds.swap_last h83) h44)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t1063 ctx m h0 h8 h33 h44 h61 h70 h83 h124 h131 h138 h183)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit52 (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h138) (Seeds.swap_first h127))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.five7 (r2696 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h44))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t1064 ctx m h0 h8 h44 h61 h70 h83 h124 h131 h138 h183)

theorem t1066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit61 (r2790 m) (Seeds.swap_last h70) (Seeds.swap_first h61) (Seeds.swap_first h180) (Seeds.swap_last h83) h8)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t1065 ctx m h0 h8 h13 h44 h61 h70 h83 h124 h138 h183)
    (fun h184 => Seeds.five2 (r2952 m) h83 (Seeds.swap_first h8) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.ct1061 m h0 h8 h13 h44 h61 h70 h83 h123 h138)
    (fun h124 => t1066 ctx m h0 h8 h13 h44 h61 h70 h83 h124 h138)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1068 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit6 (r896 m) h138 h157 h181)
    (fun h158 => Seeds.unit83 (r3503 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) h83 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit6 (r1856 m) h181 h129 (Seeds.swap_first h159))
    (fun h160 => Seeds.six5 (r2354 m) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h63) (Seeds.swap_first h129) h160)
    (fun h161 => Seeds.six31 (r2480 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h121))

theorem t1069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit52 (r1512 m) (Seeds.swap_last (Seeds.swap_first h13)) h70 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.six35 (r1946 m) h63 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h44) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h138)) h121 (Seeds.swap_first h0))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL165 (r2 m) h0 h13 h35 (Seeds.swap_last h138) h181)

theorem t1070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h121 : W121 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t1068 ctx m h8 h13 h44 h63 h70 h83 h121 h129 h138 h181)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t1069 ctx m h0 h13 h44 h63 h70 h121 h131 h138 h181)

theorem t1071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t1070 ctx m h0 h8 h13 h44 h63 h70 h83 h121 h138 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit92 (r1408 m) h138 h83 (Seeds.swap_last (Seeds.swap_first h183)) h13 (Seeds.swap_first h44) (Seeds.swap_last h121))
    (fun h184 => ctx.cL20 (r902 m) h138 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1072 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h63 : W63 m) (h131 : W131 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r2103 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit60 (r4228 m) (Seeds.swap_last h138) h27 h63)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)

theorem t1073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => t1072 ctx m h0 h8 h44 h63 h131 h138 h157)
    (fun h158 => Seeds.unit83 (r3503 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) h83 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.six53 (r1926 m) (Seeds.swap_last (Seeds.swap_first h13)) h0 h183 (Seeds.swap_last (Seeds.swap_first h138)) h70 (Seeds.swap_last h124) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t1074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit52 (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h138) (Seeds.swap_first h127))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.five7 (r2696 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h44))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t1073 ctx m h0 h8 h13 h44 h63 h70 h83 h124 h131 h138 h183)

theorem t1075 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h63 : W63 m) (h138 : W138 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r2097 m) h184 (Seeds.swap_first h25) (Seeds.swap_first h44))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit60 (r4228 m) (Seeds.swap_last h138) h27 h63)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)

theorem t1076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => t1075 ctx m h0 h8 h44 h63 h138 h157 h184)
    (fun h158 => Seeds.unit83 (r3503 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) h83 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit100 (r2267 m) (Seeds.swap_last h70) (Seeds.swap_last h8) h184 (Seeds.swap_last h159) (Seeds.swap_last h13))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t1077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t1074 ctx m h0 h8 h13 h44 h63 h70 h83 h124 h138 h183)
    (fun h184 => t1076 ctx m h0 h8 h13 h44 h63 h70 h83 h124 h138 h184)
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t1071 ctx m h0 h8 h13 h44 h63 h70 h83 h121 h138)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t1077 ctx m h0 h8 h13 h44 h63 h70 h83 h124 h138)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h70 : W70 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit98 (r1288 m) (Seeds.swap_last h138) h13 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h44) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h61 => t1067 ctx m h0 h8 h13 h44 h61 h70 h83 h138)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t1078 ctx m h0 h8 h13 h44 h63 h70 h83 h138)
    (fun h64 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h65 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t1080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h70 : W70 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => ctx.cL20 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h78) (Seeds.swap_last h138))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.ct1053 m h0 h8 h13 h44 h70 h81 h138)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t1079 ctx m h0 h8 h13 h44 h70 h83 h138)

theorem t1081 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h33 : W33 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.six39 (r3800 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_first h124) (Seeds.swap_last h33))
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1082 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h33 : W33 m) (h44 : W44 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL66 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h25 h0)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => t1081 ctx m h0 h8 h29 h33 h81 h96 h124 h138 h157)

theorem t1083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit74 (r3560 m) (Seeds.swap_first h96) (Seeds.swap_last h44) (Seeds.swap_first h156) (Seeds.swap_last h16))
    (fun h157 => t1082 ctx m h0 h8 h16 h33 h44 h81 h96 h124 h138 h157)
    (fun h158 => Seeds.unit98 (r155 m) h0 (Seeds.swap_first h16) (Seeds.swap_last h44) h70 (Seeds.swap_first h158) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit66 (r1755 m) (Seeds.swap_last h8) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h33)) h0)
    (fun h160 => Seeds.unit6 (r314 m) (Seeds.swap_last h96) h44 h160)
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t1084 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit74 (r3560 m) (Seeds.swap_first h96) (Seeds.swap_last h44) (Seeds.swap_first h156) (Seeds.swap_last h16))
    (fun h157 => Seeds.five21 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h157 (Seeds.swap_last h96) h81)
    (fun h158 => Seeds.unit98 (r155 m) h0 (Seeds.swap_first h16) (Seeds.swap_last h44) h70 (Seeds.swap_first h158) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit60 (r629 m) h81 h129 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit6 (r314 m) (Seeds.swap_last h96) h44 h160)
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t1085 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t1084 ctx m h0 h16 h44 h70 h81 h96 h124 h129 h138)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1086 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t1083 ctx m h0 h8 h16 h33 h44 h70 h81 h96 h124 h138)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t1085 ctx m h0 h16 h35 h44 h70 h81 h96 h124 h138)

theorem t1087 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.five40 (r1286 m) (Seeds.swap_last h138) (Seeds.swap_first h44) (Seeds.swap_last h16) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h124 => t1086 ctx m h0 h8 h16 h44 h70 h81 h96 h124 h138)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1088 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit98 (r155 m) h0 (Seeds.swap_first h16) (Seeds.swap_last h44) h70 (Seeds.swap_first h158) (Seeds.swap_first h138))
    (fun h159 => ctx.cL16 (r494 m) h44 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h138))
    (fun h160 => Seeds.five11 (r3198 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.five21 (r3894 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h161)) h123 (Seeds.swap_last h8))

theorem t1089 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1088 ctx m h0 h8 h16 h31 h44 h70 h81 h97 h123 h138)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit66 (r183 m) (Seeds.swap_first h35) (Seeds.swap_last h123) (Seeds.swap_first h138) (Seeds.swap_first h16))

theorem t1090 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.six39 (r1274 m) (Seeds.swap_first h70) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h131))
    (fun h61 => Seeds.unit66 (r997 m) (Seeds.swap_first h44) (Seeds.swap_first h61) h183 (Seeds.swap_first h161))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t1091 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL66 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h8) (Seeds.swap_last h180) h70)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t1090 ctx m h8 h44 h70 h81 h97 h123 h131 h161 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t1092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit98 (r155 m) h0 (Seeds.swap_first h16) (Seeds.swap_last h44) h70 (Seeds.swap_first h158) (Seeds.swap_first h138))
    (fun h159 => Seeds.unit66 (r241 m) h81 h159 h131 h70)
    (fun h160 => Seeds.five11 (r3198 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => t1091 ctx m h8 h16 h44 h70 h81 h97 h123 h131 h138 h161)

theorem t1093 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t1089 ctx m h0 h8 h16 h44 h70 h81 h97 h123 h127 h138)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t1092 ctx m h0 h8 h16 h44 h70 h81 h97 h123 h131 h138)

theorem t1094 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t1093 ctx m h0 h8 h16 h44 h70 h81 h97 h123 h138)
    (fun h124 => Seeds.five35 (r3248 m) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h44) (Seeds.swap_first h138) (Seeds.swap_first h16))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1095 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => t1087 ctx m h0 h8 h16 h44 h70 h81 h96 h138)
    (fun h97 => t1094 ctx m h0 h8 h16 h44 h70 h81 h97 h138)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL165 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h8) h70 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1096 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h44 : W44 m) (h70 : W70 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => ctx.cL20 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h78) (Seeds.swap_last h138))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t1095 ctx m h0 h8 h16 h44 h70 h81 h138)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.five2 (r54 m) h8 (Seeds.swap_last h0) h16 h83)

theorem t1097 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h70 : W70 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t1080 ctx m h0 h8 h13 h44 h70 h138)
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t1096 ctx m h0 h8 h16 h44 h70 h138)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L70 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h44 : W44 m) (h70 : W70 m) (h138 : W138 m) : False :=
  t1097 ctx m h0 h8 h44 h70 h138

theorem t1098 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h79 : W79 m) (h123 : W123 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r793 m) h123 (Seeds.swap_last h96) (Seeds.swap_last h79) (Seeds.swap_last h11))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit61 (r1397 m) h13 h34 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six24 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h101) (Seeds.swap_last h123) (Seeds.swap_first h11) (Seeds.swap_last h79))

theorem t1099 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.five35 (r998 m) h120 (Seeds.swap_last h34) (Seeds.swap_last h11) (Seeds.swap_first h44) (Seeds.swap_first h79))
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t1098 ctx m h0 h11 h13 h34 h44 h69 h79 h123 h159)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1100 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h96 : W96 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.unit66 (r1047 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h26))
    (fun h27 => Seeds.unit100 (r468 m) (Seeds.swap_first h27) (Seeds.swap_first h181) (Seeds.swap_last h0) h13 (Seeds.swap_first h159))
    (fun h28 => Seeds.six33 (r1974 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h69) (Seeds.swap_last h28) (Seeds.swap_last h11) (Seeds.swap_last h159) (Seeds.swap_last h130))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1101 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => t1100 ctx m h0 h11 h13 h34 h44 h69 h96 h130 h159 h181)
    (fun h97 => ctx.cL16 (r1754 m) (Seeds.swap_last h69) h181 h97 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit61 (r1397 m) h13 h34 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit66 (r1129 m) h13 (Seeds.swap_first h181) (Seeds.swap_last h101) h44)

theorem t1102 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h13 : W13 m) (h28 : W28 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1015 m) (Seeds.swap_first h13) (Seeds.swap_first h96) (Seeds.swap_last h184) h130)
    (fun h97 => ctx.cL16 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34) (Seeds.swap_first h69))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit61 (r1397 m) h13 h34 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six24 (r2600 m) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h184))

theorem t1103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h82 : W82 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.five32 (r1974 m) (Seeds.swap_last h69) (Seeds.swap_first h184) (Seeds.swap_last h11) (Seeds.swap_first h44) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit100 (r1302 m) (Seeds.swap_first h13) (Seeds.swap_first h184) (Seeds.swap_first h0) h27 (Seeds.swap_first h82))
    (fun h28 => t1102 ctx m h0 h13 h28 h34 h44 h69 h130 h159 h184)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h82 : W82 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => t1101 ctx m h0 h11 h13 h34 h44 h69 h130 h159 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t1103 ctx m h0 h11 h13 h34 h44 h69 h82 h130 h159 h184)
    (fun h185 => Seeds.six5 (r1494 m) (Seeds.swap_last h44) (Seeds.swap_first h13) h185 (Seeds.swap_last h130) h82 h11)

theorem t1105 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.unit66 (r1047 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h26))
    (fun h27 => Seeds.unit100 (r468 m) (Seeds.swap_first h27) (Seeds.swap_first h181) (Seeds.swap_last h0) h13 (Seeds.swap_first h159))
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => t1105 ctx m h0 h11 h13 h34 h44 h69 h83 h96 h130 h159 h181)
    (fun h97 => ctx.cL16 (r1754 m) (Seeds.swap_last h69) h181 h97 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit61 (r1397 m) h13 h34 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h34 : W34 m) (h44 : W44 m) (h60 : W60 m) (h97 : W97 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL243 (r554 m) (Seeds.swap_last h44) (Seeds.swap_last h97) (Seeds.swap_first h34) (Seeds.swap_first h11) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h83 : W83 m) (h97 : W97 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => t1107 ctx m h0 h11 h34 h44 h60 h97 h130 h159)
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => ctx.cL179 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_first h11) (Seeds.swap_last h44) (Seeds.swap_last h184) h0)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => ctx.cL14 (r1512 m) (Seeds.swap_last (Seeds.swap_first h13)) h69 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t1109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1015 m) (Seeds.swap_first h13) (Seeds.swap_first h96) (Seeds.swap_last h184) h130)
    (fun h97 => t1108 ctx m h0 h11 h13 h34 h44 h69 h83 h97 h130 h159 h184)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit61 (r1397 m) h13 h34 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => t1106 ctx m h0 h11 h13 h34 h44 h69 h83 h130 h159 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t1109 ctx m h0 h11 h13 h34 h44 h69 h83 h130 h159 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1111 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h69 : W69 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => t1099 ctx m h0 h11 h13 h34 h44 h69 h79 h130 h159)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => t1104 ctx m h0 h11 h13 h34 h44 h69 h82 h130 h159)
    (fun h83 => t1110 ctx m h0 h11 h13 h34 h44 h69 h83 h130 h159)

theorem t1112 (_ctx : Inputs G) (m : Model G) (h11 : W11 m) (h44 : W44 m) (h71 : W71 m) (h79 : W79 m) (h123 : W123 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r793 m) h123 (Seeds.swap_last h96) (Seeds.swap_last h79) (Seeds.swap_last h11))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.six24 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h101) (Seeds.swap_last h123) (Seeds.swap_first h11) (Seeds.swap_last h79))

theorem t1113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h79 : W79 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.five35 (r998 m) h120 (Seeds.swap_last h34) (Seeds.swap_last h11) (Seeds.swap_first h44) (Seeds.swap_first h79))
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t1112 ctx m h11 h44 h71 h79 h123 h159)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1114 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h82 : W82 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.six52 (r3770 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h13) (Seeds.swap_first h82) h60 (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h130) (Seeds.swap_first h44))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => L70 ctx (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h82) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h159)) h62)
    (fun h63 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => Seeds.five2 (r1878 m) (Seeds.swap_last h82) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t1115 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h83 : W83 m) (h96 : W96 m) (h130 : W130 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.unit100 (r4181 m) (Seeds.swap_last h96) (Seeds.swap_first h11) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h27 => Seeds.unit100 (r468 m) (Seeds.swap_first h27) (Seeds.swap_first h181) (Seeds.swap_last h0) h13 (Seeds.swap_first h159))
    (fun h28 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h83 : W83 m) (h96 : W96 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL163 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h181 => t1115 ctx m h0 h11 h13 h34 h44 h71 h83 h96 h130 h159 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1117 (_ctx : Inputs G) (m : Model G) (h13 : W13 m) (h44 : W44 m) (h71 : W71 m) (h83 : W83 m) (h97 : W97 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.six86 (r1034 m) (Seeds.swap_first h130) h97 (Seeds.swap_first h44) (Seeds.swap_first h83) h71 (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit60 (r1330 m) h13 h97 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h83 : W83 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t1116 ctx m h0 h11 h13 h34 h44 h71 h83 h96 h130 h159)
    (fun h97 => t1117 ctx m h13 h44 h71 h83 h97 h130 h159)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1119 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => t1113 ctx m h0 h11 h34 h44 h71 h79 h130 h159)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => t1114 ctx m h0 h11 h13 h34 h44 h71 h82 h130 h159)
    (fun h83 => t1118 ctx m h0 h11 h13 h34 h44 h71 h83 h130 h159)

theorem t1120 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h13 : W13 m) (h34 : W34 m) (h44 : W44 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => Seeds.five21 (r2232 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) h44 h11)
    (fun h68 => ctx.cL6 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0) (Seeds.swap_last h11))
    (fun h69 => t1111 ctx m h0 h11 h13 h34 h44 h69 h130 h159)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t1119 ctx m h0 h11 h13 h34 h44 h71 h130 h159)

theorem t1121 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h27 : W27 m) (h44 : W44 m) (h66 : W66 m) (h122 : W122 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => ctx.cL179 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h44 h130 (Seeds.swap_last h62))
    (fun h63 => ctx.cL89 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h122) (Seeds.swap_last h63) (Seeds.swap_last h44) (Seeds.swap_first h0))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t1122 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h44 : W44 m) (h66 : W66 m) (h122 : W122 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => t1121 ctx m h0 h11 h27 h44 h66 h122 h130 h159)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1123 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h44 : W44 m) (h62 : W62 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.unit0 (r360 m) h26 h62)
    (fun h27 => ctx.cL179 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h44 h130 (Seeds.swap_last h62))
    (fun h28 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1124 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h27 : W27 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six72 (r2454 m) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h11) h181 h159)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL165 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_last h11) h96 h184)
    (fun h185 => L70 ctx (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) h11 (Seeds.swap_first h185) h44)

theorem t1125 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t1124 ctx m h0 h11 h15 h27 h44 h65 h66 h96 h123 h130 h159)
    (fun h97 => ctx.cL243 (r554 m) (Seeds.swap_last h44) (Seeds.swap_last h97) (Seeds.swap_first h34) (Seeds.swap_first h11) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => ctx.cL3 (r3674 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h100) (Seeds.swap_last h66) h27)
    (fun h101 => Seeds.unit66 (r129 m) h101 h130 h123 (Seeds.swap_first h65))

theorem t1126 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five20 (r294 m) (Seeds.swap_last h25) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h26 => Seeds.five40 (r2558 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h27 => t1125 ctx m h0 h11 h15 h27 h34 h44 h65 h66 h123 h130 h159)
    (fun h28 => Seeds.five7 (r3984 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h28) (Seeds.swap_first h123) h65)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t1127 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h66 : W66 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => t1123 ctx m h0 h11 h44 h62 h130 h159)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => t1126 ctx m h0 h11 h15 h34 h44 h65 h66 h123 h130 h159)

theorem t1128 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h66 : W66 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.six25 (r126 m) (Seeds.swap_first h15) h130 h66 h34 h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => t1122 ctx m h0 h11 h44 h66 h122 h130 h159)
    (fun h123 => t1127 ctx m h0 h11 h15 h34 h44 h66 h123 h130 h159)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1129 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h44 : W44 m) (h71 : W71 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.five13 (r290 m) h96 (Seeds.swap_last h0) h71 h15 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h97 => Seeds.six8 (r3410 m) h0 (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.six53 (r3674 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h15) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h130) (Seeds.swap_last h0))

theorem t1130 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => t1128 ctx m h0 h11 h15 h34 h44 h66 h130 h159)
    (fun h67 => Seeds.five21 (r2232 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h159) h44 h11)
    (fun h68 => ctx.cL6 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0) (Seeds.swap_last h11))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t1129 ctx m h0 h15 h44 h71 h130 h159)

theorem t1131 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h34 : W34 m) (h44 : W44 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t1120 ctx m h0 h11 h13 h34 h44 h130 h159)
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t1130 ctx m h0 h11 h15 h34 h44 h130 h159)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_first h11))

theorem t1132 (ctx : Inputs G) (m : Model G) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit61 (r2044 m) h139 h130 (Seeds.swap_first h120) h159 (Seeds.swap_first h35))
    (fun h140 => Seeds.five2 (r1704 m) (Seeds.swap_first h120) h63 h184 h140)
    (fun h141 => Seeds.unit0 (r1812 m) h11 (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1826 m) (Seeds.swap_last h11) (Seeds.swap_last h142) (Seeds.swap_last h44))
    (fun h143 => Seeds.unit61 (r603 m) h63 h79 (Seeds.swap_last h66) (Seeds.swap_first h184) h143)

theorem t1133 (ctx : Inputs G) (m : Model G) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit6 (r392 m) h79 h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t1132 ctx m h11 h15 h35 h44 h63 h66 h79 h120 h130 h159 h184)
    (fun h185 => L70 ctx (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) h11 (Seeds.swap_first h185) h44)

theorem t1134 (ctx : Inputs G) (m : Model G) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => t1133 ctx m h11 h15 h35 h44 h63 h66 h79 h120 h130 h159)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => L70 ctx (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) (Seeds.swap_last h130) (Seeds.swap_last h83) h159)

theorem t1135 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => ctx.cL243 (r3120 m) (Seeds.swap_first h11) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h44) h35)
    (fun h63 => t1134 ctx m h11 h15 h35 h44 h63 h66 h120 h130 h159)
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => Seeds.six19 (r2966 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t1136 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit111 (r4305 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.unit0 (r1812 m) h11 (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1826 m) (Seeds.swap_last h11) (Seeds.swap_last h142) (Seeds.swap_last h44))
    (fun h143 => Seeds.six5 (r4092 m) (Seeds.swap_first h11) (Seeds.swap_first h143) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t1137 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.five40 (r368 m) (Seeds.swap_last h44) (Seeds.swap_first h11) (Seeds.swap_last h79) h35 (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => t1136 ctx m h0 h11 h15 h35 h44 h65 h66 h82 h130)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t1138 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h123 : W123 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.five21 (r288 m) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_last h44) h159 (Seeds.swap_last h130))
    (fun h62 => t1123 ctx m h0 h11 h44 h62 h130 h159)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => t1137 ctx m h0 h11 h15 h35 h44 h65 h66 h123 h130)

theorem t1139 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t1135 ctx m h0 h11 h15 h35 h44 h66 h120 h130 h159)
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => ctx.cL163 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35))
    (fun h123 => t1138 ctx m h0 h11 h15 h35 h44 h66 h123 h130 h159)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1140 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h79 : W79 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.five13 (r878 m) h120 (Seeds.swap_last h16) (Seeds.swap_last h11) (Seeds.swap_first h44) (Seeds.swap_first h79))
    (fun h121 => Seeds.six28 (r1950 m) (Seeds.swap_last h159) (Seeds.swap_last h11) h121 (Seeds.swap_first h44) h130 (Seeds.swap_first h0))
    (fun h122 => ctx.cL163 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35))
    (fun h123 => Seeds.five40 (r368 m) (Seeds.swap_last h44) (Seeds.swap_first h11) (Seeds.swap_last h79) h35 (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1141 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.five40 (r842 m) (Seeds.swap_last h16) (Seeds.swap_last h11) (Seeds.swap_last h138) (Seeds.swap_last h35) (Seeds.swap_last h65))
    (fun h139 => Seeds.unit111 (r4305 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1812 m) h11 (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1826 m) (Seeds.swap_last h11) (Seeds.swap_last h142) (Seeds.swap_last h44))
    (fun h143 => Seeds.six5 (r4092 m) (Seeds.swap_first h11) (Seeds.swap_first h143) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L70 ctx, t1131 ctx, t1139 ctx, t1140 ctx, t1141 ctx⟩

end SevenDirections.Checked.B13
