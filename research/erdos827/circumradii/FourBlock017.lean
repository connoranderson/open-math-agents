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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 18. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B17

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  ct1372 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W69 m → W79 m → W123 m → False
  ct1379 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W69 m → W82 m → W123 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL120 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W158 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  ct1461 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W79 m → W138 m → W181 m → False

theorem t1380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.ct1372 m h0 h7 h14 h28 h65 h69 h79 h123)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.ct1379 m h0 h7 h14 h28 h65 h69 h82 h123)
    (fun h83 => ctx.cL145 m h0 h7 h28 h83 h123)

theorem t1381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1380 ctx m h0 h7 h14 h28 h65 h69 h123)

theorem L248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h69 : W69 m) (h123 : W123 m) : False :=
  t1381 ctx m h0 h7 h14 h28 h69 h123

theorem t1382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five32 (r566 m) (Seeds.swap_last h79) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six8 (r2726 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => Seeds.five32 (r566 m) (Seeds.swap_last h79) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1382 ctx m h0 h7 h14 h31 h47 h79 h120)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t1383 ctx m h0 h7 h14 h33 h47 h79 h120 h140)
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t1385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r566 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h14) (Seeds.swap_first h28) (Seeds.swap_last h0) (Seeds.swap_last h42) (Seeds.swap_last h79))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => t1384 ctx m h0 h7 h14 h28 h47 h79 h120 h140)

theorem t1386 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t1385 ctx m h0 h7 h14 h28 h79 h120 h140)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L49 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h79 : W79 m) (h120 : W120 m) : False :=
  t1386 ctx m h0 h7 h14 h28 h79 h120

theorem t1387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit92 (r645 m) h0 (Seeds.swap_last h123) (Seeds.swap_last h130) (Seeds.swap_first h28) h65 (Seeds.swap_last h14))

theorem L71 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h130 : W130 m) : False :=
  t1387 ctx m h0 h7 h14 h28 h123 h130

theorem t1388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h123 : W123 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit66 (r1609 m) h67 h156 (Seeds.swap_last h46) (Seeds.swap_last h14))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => L248 ctx m h0 h7 h14 h28 h69 h123)
    (fun h70 => ctx.cL195 (r126 m) h7 h0 h70 h123 h156)
    (fun h71 => ctx.cL89 m h0 h7 h28 h71 h123)

theorem t1389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => Seeds.five0 (r314 m) (Seeds.swap_last h42) h7 (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h123))
    (fun h43 => ctx.cL17 m h0 h7 h14 h28 h43 h123)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t1388 ctx m h0 h7 h14 h28 h46 h123 h126 h156)
    (fun h47 => ctx.cL90 m h0 h7 h14 h28 h47 h123)

theorem t1390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => t1389 ctx m h0 h7 h14 h28 h123 h126 h156)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => L71 ctx m h0 h7 h14 h28 h123 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h156 : W156 m) : False :=
  t1390 ctx m h0 h7 h14 h28 h123 h156

theorem t1391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h97 : W97 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r1160 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h28) (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h42) (Seeds.swap_last h158))
    (fun h43 => ctx.cL17 m h0 h7 h14 h28 h43 h123)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL90 m h0 h7 h14 h28 h47 h123)

theorem t1392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t1391 ctx m h0 h7 h14 h28 h97 h123 h158)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t1393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1392 ctx m h0 h7 h14 h28 h35 h65 h123 h158)

theorem t1394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL45 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t1393 ctx m h0 h7 h14 h28 h35 h123 h158)

theorem L120 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h123 : W123 m) (h158 : W158 m) : False :=
  t1394 ctx m h0 h7 h14 h28 h123 h158

theorem t1395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => ctx.cL165 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) h120 (Seeds.swap_first h79) h14)
    (fun h121 => ctx.cL3 (r168 m) (Seeds.swap_last h7) h61 h70 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.six74 (r966 m) (Seeds.swap_first h181) h79 (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h120 h98 (Seeds.swap_last h140))
    (fun h43 => Seeds.unit66 (r865 m) h43 h181 (Seeds.swap_last h70) h14)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit92 (r2127 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h14)) h140 (Seeds.swap_last h63))
    (fun h46 => Seeds.unit72 (r1349 m) h14 (Seeds.swap_last h181) h79 (Seeds.swap_last h120) h46)
    (fun h47 => ctx.cL247 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t1397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h120) (Seeds.swap_last h14) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit74 (r2832 m) (Seeds.swap_first h181) (Seeds.swap_last h70) (Seeds.swap_first h97) h14)
    (fun h98 => t1396 ctx m h0 h7 h14 h29 h63 h70 h79 h98 h120 h140 h181)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit6 (r1874 m) (Seeds.swap_last h181) h70 h101)

theorem t1398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t1397 ctx m h0 h7 h14 h29 h63 h70 h79 h120 h140 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1399 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h129 : W129 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL20 (r1760 m) (Seeds.swap_last h129) h181 h157)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cK63 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) h160 h181 h140)
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t1400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.six37 (r1758 m) (Seeds.swap_last (Seeds.swap_first h14)) h181 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h121) (Seeds.swap_last h70) (Seeds.swap_last h129) h79)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t1399 ctx m h7 h14 h29 h63 h121 h129 h140 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h121 : W121 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h181) (Seeds.swap_first h7))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1400 ctx m h0 h7 h14 h29 h63 h70 h79 h121 h129 h181)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t1398 ctx m h0 h7 h14 h29 h63 h70 h79 h120 h181)
    (fun h121 => t1401 ctx m h0 h7 h14 h29 h63 h70 h79 h121 h181)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1395 ctx m h0 h7 h14 h29 h61 h70 h79 h181)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t1402 ctx m h0 h7 h14 h29 h63 h70 h79 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1404 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h70 : W70 m) (h127 : W127 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit92 (r1360 m) h127 h70 (Seeds.swap_last h181) h31 (Seeds.swap_first h14) h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h70 : W70 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h181) (Seeds.swap_first h7))
    (fun h127 => t1404 ctx m h7 h14 h29 h31 h70 h127 h181)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit52 (r1758 m) (Seeds.swap_last h129) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1406 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h70 : W70 m) (h83 : W83 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit74 (r2832 m) (Seeds.swap_first h181) (Seeds.swap_last h70) (Seeds.swap_first h97) h14)
    (fun h98 => Seeds.unit107 (r2088 m) h29 h98 (Seeds.swap_first h7) h129 (Seeds.swap_last h83))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL87 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) (Seeds.swap_first h100) (Seeds.swap_last h42))
    (fun h101 => Seeds.unit6 (r1874 m) (Seeds.swap_last h181) h70 h101)

theorem t1407 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h70 : W70 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.five21 (r3854 m) (Seeds.swap_first h70) (Seeds.swap_last h96) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h121))
    (fun h97 => Seeds.unit74 (r2832 m) (Seeds.swap_first h181) (Seeds.swap_last h70) (Seeds.swap_first h97) h14)
    (fun h98 => Seeds.unit107 (r2088 m) h29 h98 (Seeds.swap_first h7) h129 (Seeds.swap_last h83))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1874 m) (Seeds.swap_last h181) h70 h101)

theorem t1408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h70 : W70 m) (h83 : W83 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r157 m) (Seeds.swap_first h46) (Seeds.swap_first h120) h181 (Seeds.swap_first h83))
    (fun h121 => t1407 ctx m h7 h14 h29 h33 h46 h70 h83 h121 h129 h181)
    (fun h122 => ctx.cL195 m h0 h7 h46 h122 h181)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t1409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h83 : W83 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => t1406 ctx m h7 h14 h29 h33 h42 h70 h83 h129 h181)
    (fun h43 => Seeds.unit66 (r865 m) h43 h181 (Seeds.swap_last h70) h14)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => t1408 ctx m h0 h7 h14 h29 h33 h46 h70 h83 h129 h181)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h70 : W70 m) (h83 : W83 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h181) (Seeds.swap_first h7))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1409 ctx m h0 h7 h14 h29 h33 h70 h83 h129 h181)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h70 : W70 m) (h83 : W83 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1405 ctx m h0 h7 h14 h29 h31 h70 h181)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t1410 ctx m h0 h7 h14 h29 h33 h70 h83 h181)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t1412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h70 : W70 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1403 ctx m h0 h7 h14 h29 h70 h79 h181)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t1411 ctx m h0 h7 h14 h29 h70 h83 h181)

theorem L214 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h70 : W70 m) (h181 : W181 m) : False :=
  t1412 ctx m h0 h7 h14 h29 h70 h181

theorem t1413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h64 : W64 m) (h129 : W129 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL4 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h129) h183)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit52 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last h46) (Seeds.swap_last h35))

theorem t1414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h129 : W129 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => ctx.cL143 (r1716 m) h129 (Seeds.swap_first h0) (Seeds.swap_last h64) h157 (Seeds.swap_first h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1414 ctx m h0 h29 h47 h64 h79 h129 h157 h183)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL87 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 (Seeds.swap_first h138) (Seeds.swap_first h183))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL70 (r902 m) h138 h121 (Seeds.swap_first h0) (Seeds.swap_first h43) (Seeds.swap_last h64))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => t1413 ctx m h0 h7 h14 h29 h46 h64 h129 h157 h183)
    (fun h47 => t1415 ctx m h0 h7 h14 h29 h47 h64 h129 h138 h157 h183)

theorem t1417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h64 : W64 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL281 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) h138 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit52 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last h46) (Seeds.swap_last h35))

theorem t1418 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => Seeds.five35 (r2402 m) (Seeds.swap_first h67) (Seeds.swap_first h121) h98 h157 (Seeds.swap_first h47))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.six29 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h14) h47 h69 (Seeds.swap_first h183) (Seeds.swap_first h79))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t1419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h47 : W47 m) (h64 : W64 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1418 ctx m h0 h14 h29 h47 h64 h79 h98 h121 h130 h157 h183)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL87 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 (Seeds.swap_first h138) (Seeds.swap_first h183))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h98 : W98 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL70 (r902 m) h138 h121 (Seeds.swap_first h0) (Seeds.swap_first h43) (Seeds.swap_last h64))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => t1417 ctx m h0 h7 h14 h29 h46 h64 h138 h157 h183)
    (fun h47 => t1419 ctx m h0 h7 h14 h29 h47 h64 h98 h121 h130 h138 h157 h183)

theorem t1421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL143 (r302 m) h96 (Seeds.swap_first h64) (Seeds.swap_last h0) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => t1420 ctx m h0 h7 h14 h29 h64 h98 h121 h130 h138 h157 h183)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL143 (r4032 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h138 : W138 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1416 ctx m h0 h7 h14 h29 h64 h121 h129 h138 h157 h183)
    (fun h130 => t1421 ctx m h0 h7 h14 h29 h64 h121 h130 h138 h157 h183)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit74 (r4260 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h157) (Seeds.swap_last h180) h29)
    (fun h181 => Seeds.unit6 (r896 m) h138 h157 h181)
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => t1422 ctx m h0 h7 h14 h29 h64 h121 h138 h157 h183)
    (fun h184 => ctx.cL20 (r902 m) h138 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h121 : W121 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h64 => t1423 ctx m h0 h7 h14 h29 h64 h121 h138 h157)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit100 (r110 m) (Seeds.swap_first h29) h138 (Seeds.swap_last h61) h66 h157)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL89 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h124 (Seeds.swap_first h69))
    (fun h70 => Seeds.six77 (r3060 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h43) (Seeds.swap_first h157) (Seeds.swap_last h33) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h70)) h138)
    (fun h71 => Seeds.unit72 (r1383 m) (Seeds.swap_first h124) (Seeds.swap_last h71) (Seeds.swap_last h185) (Seeds.swap_last h33) h138)

theorem t1426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit74 (r4260 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h157) (Seeds.swap_last h180) h29)
    (fun h181 => Seeds.unit6 (r896 m) h138 h157 h181)
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => Seeds.six5 (r3002 m) h33 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h61) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h43))
    (fun h184 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t1425 ctx m h0 h14 h29 h33 h43 h61 h124 h138 h157 h185)

theorem t1427 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit61 (r670 m) (Seeds.swap_first h82) (Seeds.swap_last h43) h14 (Seeds.swap_last h138) (Seeds.swap_first h157))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit74 (r4260 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h157) (Seeds.swap_last h180) h29)
    (fun h181 => Seeds.unit6 (r896 m) h138 h157 h181)
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => Seeds.five36 (r204 m) (Seeds.swap_last h14) h61 (Seeds.swap_first h34) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h184 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t1427 ctx m h0 h7 h14 h34 h43 h138 h157 h185)

theorem t1429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3084 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h43) (Seeds.swap_first h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t1426 ctx m h0 h7 h14 h29 h33 h43 h61 h124 h138 h157)
    (fun h34 => t1428 ctx m h0 h7 h14 h29 h34 h43 h61 h138 h157)
    (fun h35 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t1430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h98 : W98 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL12 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_first h31) h47)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL6 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h138))
    (fun h34 => ctx.cL3 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h138) (Seeds.swap_last h29))
    (fun h35 => ctx.cL165 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h61)) h7)

theorem t1431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => t1430 ctx m h0 h7 h14 h29 h47 h61 h98 h138 h157)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit72 (r1343 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h61) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h157))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t1432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t1429 ctx m h0 h7 h14 h29 h43 h61 h124 h138 h157)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.five35 (r158 m) h61 (Seeds.swap_last h14) h29 (Seeds.swap_first h46) (Seeds.swap_first h157))
    (fun h47 => t1431 ctx m h0 h7 h14 h29 h47 h61 h138 h157)

theorem t1433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1432 ctx m h0 h7 h14 h29 h61 h124 h138 h157)
    (fun h62 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t1424 ctx m h0 h7 h14 h29 h121 h138 h157)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t1433 ctx m h0 h7 h14 h29 h124 h138 h157)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h138 : W138 m) (h157 : W157 m) : False :=
  t1434 ctx m h0 h7 h14 h29 h138 h157

theorem t1435 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.five35 (r852 m) (Seeds.swap_first h0) h140 h25 (Seeds.swap_first h161) h99)

theorem t1436 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h62 : W62 m) (h70 : W70 m) (h99 : W99 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL128 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45) h33)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL163 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h99 (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h7) h83)

theorem t1437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h62 : W62 m) (h99 : W99 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit59 (r1661 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h126)) h67 h141 (Seeds.swap_first h0))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL44 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h45 (Seeds.swap_first h69))
    (fun h70 => t1436 ctx m h7 h14 h25 h33 h45 h62 h70 h99)
    (fun h71 => ctx.cL210 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h71 h99 (Seeds.swap_last h62))

theorem t1438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h62 : W62 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t1435 ctx m h0 h14 h25 h33 h45 h99 h140)
    (fun h141 => t1437 ctx m h0 h7 h14 h25 h33 h45 h62 h99 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h64 : W64 m) (h99 : W99 m) (h126 : W126 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit59 (r1661 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h126)) h67 h141 (Seeds.swap_first h0))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL44 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h45 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t1440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h64 : W64 m) (h99 : W99 m) (h123 : W123 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit60 (r611 m) h45 h126 (Seeds.swap_first h181))
    (fun h182 => ctx.cL20 (r1736 m) (Seeds.swap_last h123) h182 h158)
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => t1439 ctx m h0 h14 h33 h45 h64 h99 h126 h141 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h64 : W64 m) (h99 : W99 m) (h123 : W123 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t1440 ctx m h0 h7 h14 h25 h33 h45 h64 h99 h123 h126 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h64 : W64 m) (h99 : W99 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t1441 ctx m h0 h7 h14 h25 h33 h45 h64 h99 h123 h126 h158)
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => Seeds.unit60 (r2053 m) (Seeds.swap_last h14) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit111 (r681 m) (Seeds.swap_last h25) (Seeds.swap_first h33) (Seeds.swap_last h161) (Seeds.swap_last h14) (Seeds.swap_first h64) (Seeds.swap_first h126))

theorem t1443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h64 : W64 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h123 => t1442 ctx m h0 h7 h14 h25 h33 h45 h64 h99 h123 h126)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t1438 ctx m h0 h7 h14 h25 h33 h45 h62 h99 h126)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => t1443 ctx m h0 h7 h14 h25 h33 h45 h64 h99 h126)
    (fun h65 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t1445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h97 => ctx.cL20 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h98 => ctx.cL115 (r2168 m) (Seeds.swap_first h25) (Seeds.swap_first h33) h98 h45 h7)
    (fun h99 => t1444 ctx m h0 h7 h14 h25 h33 h45 h99 h126)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t1446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.five37 (r1278 m) (Seeds.swap_last h45) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r611 m) h45 h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL66 (r1152 m) (Seeds.swap_last h45) (Seeds.swap_last h140) h7 (Seeds.swap_last (Seeds.swap_first h99)) h185)

theorem t1447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h97 => ctx.cL20 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h98 => ctx.cL152 (r1152 m) (Seeds.swap_last h45) (Seeds.swap_last h140) h7 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => t1446 ctx m h0 h7 h26 h33 h45 h99 h126 h140 h160)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t1448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => t1447 ctx m h0 h7 h26 h33 h45 h126 h140 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t1449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.six26 (r246 m) (Seeds.swap_first h33) h67 (Seeds.swap_last h0) h45 (Seeds.swap_first h141) h126)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL44 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h45 (Seeds.swap_first h69))
    (fun h70 => Seeds.six49 (r4128 m) h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t1450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h63 : W63 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.five37 (r1278 m) (Seeds.swap_last h45) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r611 m) h45 h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit6 (r926 m) (Seeds.swap_last h126) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => t1449 ctx m h0 h7 h14 h33 h45 h99 h125 h126 h141 h158 h184)
    (fun h185 => Seeds.unit72 (r4217 m) (Seeds.swap_last h99) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t1451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five36 (r3438 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1450 ctx m h0 h7 h14 h26 h33 h45 h63 h99 h125 h126 h141 h158)
    (fun h64 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h65 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t1452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1451 ctx m h0 h7 h14 h26 h33 h45 h99 h125 h126 h141 h158)

theorem t1453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h97 => ctx.cL20 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t1452 ctx m h0 h7 h14 h26 h33 h45 h99 h126 h141 h158)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem t1454 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h64 : W64 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.five37 (r1278 m) (Seeds.swap_last h45) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r611 m) h45 h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six62 (r144 m) h141 h160 h61 h45 (Seeds.swap_last h14) (Seeds.swap_first h126))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.five21 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h160) h141 (Seeds.swap_last h14))
    (fun h64 => t1454 ctx m h0 h7 h14 h26 h33 h45 h64 h126 h160)
    (fun h65 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t1456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t1453 ctx m h0 h7 h14 h26 h33 h45 h126 h141 h158)
    (fun h159 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h160 => t1455 ctx m h0 h7 h14 h26 h33 h45 h126 h141 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t1457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t1448 ctx m h0 h7 h14 h26 h33 h45 h126 h140)
    (fun h141 => t1456 ctx m h0 h7 h14 h26 h33 h45 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t1445 ctx m h0 h7 h14 h25 h33 h45 h126)
    (fun h26 => t1457 ctx m h0 h7 h14 h26 h33 h45 h126)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem L203 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h45 : W45 m) (h126 : W126 m) : False :=
  t1458 ctx m h0 h7 h14 h33 h45 h126

theorem t1459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit107 (r2839 m) (Seeds.swap_last h47) h138 (Seeds.swap_first h33) h65 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => t1459 ctx m h0 h7 h14 h25 h33 h47 h65 h138)

theorem t1461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t1460 ctx m h0 h7 h14 h25 h33 h47 h79 h138 h181)
    (fun h26 => Seeds.six11 (r3600 m) h7 h26 (Seeds.swap_last h181) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h79))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit83 (r4222 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h28) (Seeds.swap_first h47) (Seeds.swap_first h14) (Seeds.swap_last h79) (Seeds.swap_last h138))
    (fun h29 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L248 ctx, L49 ctx, L71 ctx, L260 ctx, L120 ctx, L214 ctx, L286 ctx, L203 ctx, t1461 ctx⟩

end SevenDirections.Checked.B17
