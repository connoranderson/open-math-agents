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
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 1. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B0

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  ct46 : ∀ m : Model G, W0 m → W8 m → W28 m → W32 m → W46 m → W125 m → False
  ct57 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W46 m → W125 m → W156 m → False
  ct72 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W46 m → W60 m → W125 m → W161 m → False
  ct75 : ∀ m : Model G, W0 m → W8 m → W28 m → W35 m → W46 m → W63 m → W125 m → W161 m → W181 m → False
  ct77 : ∀ m : Model G, W0 m → W8 m → W13 m → W28 m → W35 m → W46 m → W63 m → W125 m → W182 m → False
  ct79 : ∀ m : Model G, W0 m → W8 m → W15 m → W35 m → W46 m → W63 m → W125 m → W161 m → W182 m → False

theorem L0 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h122 : W122 m) : False :=
  Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122))

theorem K63 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (_h7 : W7 m) (h26 : W26 m) (_h63 : W63 m) (h122 : W122 m) : False :=
  L0 ctx (r25 m) (Seeds.swap_last h0) h26 (Seeds.swap_last h122)

theorem L1 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h6 : W6 m) : False :=
  Seeds.unit0 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h6)

theorem t1 (_ctx : Inputs G) (m : Model G) (h13 : W13 m) (h28 : W28 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h126 : W126 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r872 m) h126 h156 h180)
    (fun h181 => Seeds.unit60 (r1330 m) h13 h97 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit66 (r1135 m) (Seeds.swap_first h13) (Seeds.swap_first h97) (Seeds.swap_last h185) h142)

theorem t2 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.six4 (r158 m) h0 (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_first h139) (Seeds.swap_last h8) h97 (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit60 (r2765 m) h97 h13 (Seeds.swap_first h141))
    (fun h142 => t1 ctx m h13 h28 h46 h97 h125 h126 h142 h156)
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t3 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => t2 ctx m h0 h8 h13 h28 h32 h46 h97 h125 h126 h156)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => Seeds.unit6 (r198 m) (Seeds.swap_last h13) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t4 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h181 => Seeds.six29 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h129) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_first h125))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.six6 (r3294 m) (Seeds.swap_last h142) (Seeds.swap_last h32) (Seeds.swap_first h97) (Seeds.swap_last h185) (Seeds.swap_first h156) (Seeds.swap_first h129) (Seeds.swap_last h46))

theorem t5 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.six4 (r158 m) h0 (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_first h139) (Seeds.swap_last h8) h97 (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => t4 ctx m h0 h8 h15 h28 h32 h46 h97 h125 h129 h142 h156)
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t6 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t5 ctx m h0 h8 h15 h28 h32 h46 h97 h125 h129 h156)
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t7 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.five35 (r2672 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h28) (Seeds.swap_first h60) (Seeds.swap_first h8))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t8 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h97 : W97 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h139 => Seeds.six4 (r158 m) h0 (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_first h139) (Seeds.swap_last h8) h97 (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t9 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h97 : W97 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t8 ctx m h0 h8 h17 h28 h32 h46 h63 h66 h97 h156)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t10 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => t7 ctx m h0 h8 h17 h28 h32 h46 h60 h125 h156)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t9 ctx m h0 h8 h17 h28 h32 h46 h63 h97 h125 h156)
    (fun h64 => Seeds.five18 (r3846 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h32)) h0 h64 h28)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t11 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t3 ctx m h0 h8 h13 h28 h32 h46 h97 h125 h156)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t6 ctx m h0 h8 h15 h28 h32 h46 h97 h125 h156)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t10 ctx m h0 h8 h17 h28 h32 h46 h97 h125 h156)

theorem t12 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h46 : W46 m) (h70 : W70 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.six19 (r3086 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.five40 (r2534 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h64 => Seeds.unit74 (r2849 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t13 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.five7 (r2940 m) (Seeds.swap_first h99) (Seeds.swap_first h28) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h13))
    (fun h70 => t12 ctx m h0 h8 h13 h28 h46 h70 h99 h125)
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t14 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h99 : W99 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit58 (r3949 m) (Seeds.swap_last h69) h0 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h8))
    (fun h70 => Seeds.six19 (r3086 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t15 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h181 => Seeds.six29 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h129) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_first h125))
    (fun h182 => Seeds.five37 (r3062 m) (Seeds.swap_first h125) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h32))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.six17 (r3158 m) h185 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t16 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t15 ctx m h0 h8 h15 h28 h32 h46 h63 h66 h80 h125 h129 h156)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit58 (r3949 m) (Seeds.swap_last h69) h0 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h8))
    (fun h70 => Seeds.five40 (r2534 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t17 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit100 (r338 m) h28 (Seeds.swap_first h129) h8 h78 (Seeds.swap_first h156))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t16 ctx m h0 h8 h15 h28 h32 h46 h63 h80 h125 h129 h156)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r924 m) (Seeds.swap_last h15) (Seeds.swap_last h46) (Seeds.swap_last h82))
    (fun h83 => Seeds.six19 (r2006 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h0))

theorem t18 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => t14 ctx m h0 h8 h15 h32 h46 h60 h99 h125)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t17 ctx m h0 h8 h15 h28 h32 h46 h63 h125 h129 h156)
    (fun h64 => Seeds.unit60 (r4236 m) (Seeds.swap_last h15) (Seeds.swap_last h28) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t19 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t18 ctx m h0 h8 h15 h28 h32 h46 h99 h125 h129 h156)
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t20 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h99 : W99 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h139 => Seeds.unit80 (r978 m) h8 (Seeds.swap_last h17) (Seeds.swap_first h63) h139 h32 h156)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit83 (r616 m) (Seeds.swap_first h99) (Seeds.swap_first h141) h8 h0 h28 h63)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t21 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => t7 ctx m h0 h8 h17 h28 h32 h46 h60 h125 h156)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t20 ctx m h0 h8 h17 h28 h32 h46 h63 h99 h156)
    (fun h64 => Seeds.five18 (r3846 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h32)) h0 h64 h28)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t22 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t13 ctx m h0 h8 h13 h28 h32 h46 h99 h125)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t19 ctx m h0 h8 h15 h28 h32 h46 h99 h125 h156)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t21 ctx m h0 h8 h17 h28 h32 h46 h99 h125 h156)

theorem t23 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h97 => t11 ctx m h0 h8 h28 h32 h46 h97 h125 h156)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t22 ctx m h0 h8 h28 h32 h46 h99 h125 h156)
    (fun h100 => Seeds.five8 (r2334 m) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h100) (Seeds.swap_first h8) (Seeds.swap_last h46))
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t24 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six11 (r2720 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.six5 (r86 m) (Seeds.swap_last h126) (Seeds.swap_last h0) (Seeds.swap_first h82) (Seeds.swap_last h60) h13 h32)
    (fun h83 => Seeds.five21 (r3374 m) h83 (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h126)))

theorem t25 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.five40 (r2534 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t26 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h96 : W96 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => t24 ctx m h0 h8 h13 h28 h32 h46 h60 h96 h126 h160)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t25 ctx m h0 h8 h13 h28 h32 h46 h63 h125)
    (fun h64 => Seeds.unit74 (r2849 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t27 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h96 : W96 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t26 ctx m h0 h8 h13 h28 h32 h46 h96 h125 h126 h160)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => Seeds.unit6 (r198 m) (Seeds.swap_last h13) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t28 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h130 => Seeds.unit52 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t29 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h69 : W69 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six11 (r2720 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h81 => Seeds.six47 (r1496 m) h0 h69 h81 (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h60)) h185 (Seeds.swap_first h126))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five21 (r3374 m) h83 (Seeds.swap_last h60) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h126)))

theorem t30 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h69 : W69 m) (h96 : W96 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r158 m) h60 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1335 m) h32 (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => t29 ctx m h0 h8 h17 h28 h32 h46 h60 h69 h96 h126 h160 h185)

theorem t31 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h69 : W69 m) (h96 : W96 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t30 ctx m h0 h8 h17 h28 h32 h46 h60 h69 h96 h125 h126 h160)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t32 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h96 : W96 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => t31 ctx m h0 h8 h17 h28 h32 h46 h60 h69 h96 h125 h160)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t33 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h96 : W96 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => t32 ctx m h0 h8 h17 h28 h32 h46 h60 h96 h125 h160)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit66 (r1023 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_first h32))
    (fun h64 => Seeds.five18 (r3846 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h32)) h0 h64 h28)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t34 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h96 : W96 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t27 ctx m h0 h8 h13 h28 h32 h46 h96 h125 h160)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t28 ctx m h0 h8 h15 h32 h125 h160)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t33 ctx m h0 h8 h17 h28 h32 h46 h96 h125 h160)

theorem t35 (_ctx : Inputs G) (m : Model G) (h13 : W13 m) (h28 : W28 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h142 : W142 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r1760 m) (Seeds.swap_last h180) h142 h160)
    (fun h181 => Seeds.unit60 (r1330 m) h13 h97 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit66 (r1135 m) (Seeds.swap_first h13) (Seeds.swap_first h97) (Seeds.swap_last h185) h142)

theorem t36 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.six4 (r158 m) h0 (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_first h139) (Seeds.swap_last h8) h97 (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => t35 ctx m h13 h28 h46 h97 h125 h142 h160)
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t37 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t36 ctx m h0 h8 h13 h28 h32 h46 h97 h125 h126 h160)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => Seeds.unit6 (r198 m) (Seeds.swap_last h13) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.five3 (r1692 m) (Seeds.swap_last h131) (Seeds.swap_last h125) (Seeds.swap_last h8) (Seeds.swap_last h32))

theorem t38 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h97 : W97 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.five21 (r1616 m) (Seeds.swap_first h138) h185 (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h28) (Seeds.swap_first h32))
    (fun h139 => Seeds.six4 (r158 m) h0 (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_first h139) (Seeds.swap_last h8) h97 (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.six11 (r746 m) h60 h97 h141 (Seeds.swap_last (Seeds.swap_first h0)) h28 h8)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t39 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h69 : W69 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit6 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h97) (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1335 m) h32 (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => t38 ctx m h0 h8 h17 h28 h32 h46 h60 h97 h185)

theorem t40 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h60 : W60 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => t39 ctx m h0 h8 h17 h28 h32 h46 h60 h69 h97 h125)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t41 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h66 : W66 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r2329 m) h66 h138 (Seeds.swap_last h46) (Seeds.swap_last h32))
    (fun h139 => Seeds.six4 (r158 m) h0 (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_first h139) (Seeds.swap_last h8) h97 (Seeds.swap_first h28))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit60 (r2767 m) (Seeds.swap_last h32) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t42 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => t41 ctx m h0 h8 h17 h28 h32 h46 h66 h97)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t43 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => t40 ctx m h0 h8 h17 h28 h32 h46 h60 h97 h125)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t42 ctx m h0 h8 h17 h28 h32 h46 h63 h97 h125)
    (fun h64 => Seeds.five18 (r3846 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h32)) h0 h64 h28)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t44 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t37 ctx m h0 h8 h13 h28 h32 h46 h97 h125 h160)
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t28 ctx m h0 h8 h15 h32 h125 h160)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t43 ctx m h0 h8 h17 h28 h32 h46 h97 h125)

theorem t45 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t34 ctx m h0 h8 h28 h32 h46 h96 h125 h160)
    (fun h97 => t44 ctx m h0 h8 h28 h32 h46 h97 h125 h160)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit61 (r3542 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h99) (Seeds.swap_last h32) (Seeds.swap_first h0))
    (fun h100 => Seeds.five8 (r2334 m) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h100) (Seeds.swap_first h8) (Seeds.swap_last h46))
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t46 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => t23 ctx m h0 h8 h28 h32 h46 h125 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t45 ctx m h0 h8 h28 h32 h46 h125 h160)
    (fun h161 => Seeds.five2 (r768 m) h28 (Seeds.swap_first h0) h32 h161)

theorem t47 (_ctx : Inputs G) (m : Model G) (h28 : W28 m) (h46 : W46 m) (h70 : W70 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r1671 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h46) h180 (Seeds.swap_last h70) (Seeds.swap_last h28))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit61 (r1327 m) h125 h126 (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h185)) h70)

theorem t48 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h70 : W70 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit100 (r1671 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h46) h180 (Seeds.swap_last h70) (Seeds.swap_last h28))
    (fun h181 => Seeds.six29 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h129) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_first h125))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit72 (r1359 m) (Seeds.swap_first h125) (Seeds.swap_last h70) h185 (Seeds.swap_last h15) h156)

theorem t49 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h70 : W70 m) (h125 : W125 m) (h129 : W129 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => t48 ctx m h0 h8 h15 h28 h46 h70 h125 h129 h156)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.five6 (r168 m) (Seeds.swap_last h8) (Seeds.swap_last h60) h17 h35 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t50 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h70 : W70 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => t47 ctx m h28 h46 h70 h125 h126 h156)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.five2 (r1526 m) h70 (Seeds.swap_last (Seeds.swap_first h60)) h0 (Seeds.swap_first h128))
    (fun h129 => t49 ctx m h0 h8 h28 h35 h46 h60 h70 h125 h129 h156)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t51 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.five35 (r180 m) (Seeds.swap_last h8) h68 (Seeds.swap_first h28) (Seeds.swap_first h35) h156)
    (fun h69 => Seeds.five35 (r2672 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h28) (Seeds.swap_first h60) (Seeds.swap_first h8))
    (fun h70 => t50 ctx m h0 h8 h28 h35 h46 h60 h70 h125 h156)
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t52 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six28 (r1688 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h15) (Seeds.swap_last h8) h35 h63 h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.five3 (r530 m) (Seeds.swap_first h46) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h83 => Seeds.six47 (r3048 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) h66 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h63)) h83)

theorem t53 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h66 : W66 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r122 m) h13 h66)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => t52 ctx m h8 h15 h28 h35 h46 h63 h66 h125 h156)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t54 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t53 ctx m h0 h8 h28 h35 h46 h63 h66 h125 h156)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.five35 (r180 m) (Seeds.swap_last h8) h68 (Seeds.swap_first h28) (Seeds.swap_first h35) h156)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.six24 (r1130 m) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h35) h156)
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t55 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h35 : W35 m) (h64 : W64 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r4226 m) (Seeds.swap_last h126) h28 h64)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.five35 (r1502 m) h64 h17 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h128) (Seeds.swap_first h156))
    (fun h129 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t56 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h64 : W64 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit74 (r2849 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => Seeds.unit60 (r4236 m) (Seeds.swap_last h15) (Seeds.swap_last h28) (Seeds.swap_last h64))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t55 ctx m h0 h8 h17 h28 h35 h64 h125 h156)

theorem t57 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => t51 ctx m h0 h8 h28 h35 h46 h60 h125 h156)
    (fun h61 => Seeds.unit6 (r288 m) (Seeds.swap_last h61) h8 h125)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t54 ctx m h0 h8 h28 h35 h46 h63 h125 h156)
    (fun h64 => t56 ctx m h0 h8 h28 h35 h46 h64 h125 h156)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t58 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h125 : W125 m) (h128 : W128 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.five37 (r3012 m) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h83 => Seeds.six1 (r2880 m) h128 h35 (Seeds.swap_first h28) h83 (Seeds.swap_first h125) h161)

theorem t59 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit74 (r2763 m) (Seeds.swap_last h68) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h0) h138)
    (fun h69 => Seeds.unit92 (r4242 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0) h28 (Seeds.swap_last h69) (Seeds.swap_last h13) (Seeds.swap_first h161))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t60 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => t58 ctx m h0 h8 h13 h28 h35 h60 h125 h128 h161)
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => t59 ctx m h0 h8 h13 h28 h35 h46 h60 h125 h130 h138 h161)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t61 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h68 : W68 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.five37 (r3012 m) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h83 => Seeds.six33 (r3048 m) h161 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h125) (Seeds.swap_last h68) h83 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h28)))

theorem t62 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => t61 ctx m h0 h8 h13 h28 h35 h60 h68 h125 h161)
    (fun h69 => Seeds.unit92 (r4242 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0) h28 (Seeds.swap_last h69) (Seeds.swap_last h13) (Seeds.swap_first h161))
    (fun h70 => Seeds.unit100 (r1671 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h46) h180 (Seeds.swap_last h70) (Seeds.swap_last h28))
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t63 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => t58 ctx m h0 h8 h13 h28 h35 h60 h125 h128 h161)
    (fun h129 => Seeds.five0 (r318 m) (Seeds.swap_last h13) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h125))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t64 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t62 ctx m h0 h8 h13 h28 h35 h46 h60 h125 h161 h180)
    (fun h181 => t63 ctx m h0 h8 h13 h28 h35 h60 h125 h142 h161 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t65 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t60 ctx m h0 h8 h13 h28 h35 h46 h60 h125 h138 h161)
    (fun h139 => Seeds.unit66 (r399 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h139) (Seeds.swap_first h46))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => t64 ctx m h0 h8 h13 h28 h35 h46 h60 h125 h142 h161)
    (fun h143 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t66 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h125 : W125 m) (h128 : W128 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.five37 (r3012 m) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h83 => Seeds.six1 (r2880 m) h128 h35 (Seeds.swap_first h28) h83 (Seeds.swap_first h125) h161)

theorem t67 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h125 : W125 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => t66 ctx m h0 h8 h15 h28 h35 h60 h125 h128 h161)
    (fun h129 => Seeds.five2 (r4032 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t68 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h125 : W125 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.five37 (r3012 m) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h83 => Seeds.five21 (r1754 m) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h15)) h35 (Seeds.swap_last (Seeds.swap_first h28)))

theorem t69 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h60 : W60 m) (h125 : W125 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => t68 ctx m h0 h8 h15 h28 h35 h60 h125 h128 h180)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t70 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t69 ctx m h0 h8 h15 h28 h35 h60 h125 h142 h180)
    (fun h181 => Seeds.unit66 (r409 m) h15 (Seeds.swap_first h181) (Seeds.swap_last h161) h46)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t71 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit66 (r399 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h139) (Seeds.swap_first h46))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t67 ctx m h0 h8 h15 h28 h35 h60 h125 h141 h161)
    (fun h142 => t70 ctx m h0 h8 h15 h28 h35 h46 h60 h125 h142 h161)
    (fun h143 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t72 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h60 : W60 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t65 ctx m h0 h8 h13 h28 h35 h46 h60 h125 h161)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => t71 ctx m h0 h8 h15 h28 h35 h46 h60 h125 h161)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.five6 (r168 m) (Seeds.swap_last h8) (Seeds.swap_last h60) h17 h35 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t73 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h125 : W125 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => Seeds.unit60 (r4200 m) (Seeds.swap_last h67) h8 h125)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit66 (r363 m) h70 h161 (Seeds.swap_first h125) h63)
    (fun h71 => Seeds.five22 (r1278 m) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_first h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t74 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t73 ctx m h0 h8 h13 h46 h63 h80 h125 h161)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.six24 (r1730 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h83) h181)

theorem t75 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t74 ctx m h0 h8 h13 h28 h35 h46 h63 h125 h161 h181)
    (fun h14 => Seeds.five3 (r1476 m) (Seeds.swap_last h14) (Seeds.swap_last h8) (Seeds.swap_last h125) h35)
    (fun h15 => Seeds.five32 (r1730 m) h181 (Seeds.swap_last h125) (Seeds.swap_first h15) h35 (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t76 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r128 m) h13 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six16 (r3048 m) (Seeds.swap_first h125) h138 (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_last h182) (Seeds.swap_last h80) (Seeds.swap_last h35))
    (fun h81 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit73 (r4120 m) (Seeds.swap_first h83) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t77 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => t76 ctx m h0 h8 h13 h28 h35 h46 h63 h125 h138 h182)
    (fun h139 => Seeds.unit66 (r399 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h139) (Seeds.swap_first h46))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t78 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h35 : W35 m) (h63 : W63 m) (h125 : W125 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five2 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127) h125 h8)
    (fun h128 => Seeds.five34 (r1442 m) (Seeds.swap_first h15) h63 h128 (Seeds.swap_last h125) (Seeds.swap_first h161))
    (fun h129 => Seeds.five2 (r4032 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => Seeds.unit74 (r1423 m) (Seeds.swap_first h161) (Seeds.swap_first h125) (Seeds.swap_first h130) h63)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t79 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit66 (r399 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h139) (Seeds.swap_first h46))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t78 ctx m h0 h8 h15 h35 h63 h125 h141 h161)
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L0 ctx, K63 ctx, L1 ctx, t46 ctx, t57 ctx, t72 ctx, t75 ctx, t77 ctx, t79 ctx⟩

end SevenDirections.Checked.B0
