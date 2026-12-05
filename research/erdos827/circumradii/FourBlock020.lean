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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 21. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B20

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  ct1588 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W67 m → W129 m → False
  ct1607 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W67 m → W129 m → False
  ct1617 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W43 m → W67 m → W129 m → False
  ct1622 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W43 m → W67 m → W98 m → W129 m → W156 m → False
  ct1623 : ∀ m : Model G, W7 m → W14 m → W28 m → W35 m → W43 m → W67 m → W98 m → W161 m → W181 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL253 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W125 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  ct1702 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W80 m → W185 m → False
  ct1704 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W43 m → W82 m → W129 m → W139 m → W185 m → False

theorem t1624 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.ct1623 m h7 h14 h28 h35 h43 h67 h98 h161 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => Seeds.six72 (r2238 m) h7 (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h14) h98 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t1625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.ct1622 m h0 h7 h14 h28 h35 h43 h67 h98 h129 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1130 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t1624 ctx m h7 h14 h28 h35 h43 h67 h98 h129 h161)

theorem t1626 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h99 : W99 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t1627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t1625 ctx m h0 h7 h14 h28 h35 h43 h67 h98 h129)
    (fun h99 => t1626 ctx m h0 h7 h28 h67 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t1628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.ct1617 m h0 h7 h14 h27 h35 h43 h67 h129)
    (fun h28 => t1627 ctx m h0 h7 h14 h28 h35 h43 h67 h129)
    (fun h29 => ctx.cL20 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t1629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.ct1588 m h0 h7 h14 h33 h43 h67 h129)
    (fun h34 => ctx.ct1607 m h0 h7 h14 h34 h43 h67 h129)
    (fun h35 => t1628 ctx m h0 h7 h14 h35 h43 h67 h129)

theorem L186 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h67 : W67 m) (h129 : W129 m) : False :=
  t1629 ctx m h0 h7 h14 h43 h67 h129

theorem t1630 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h82 : W82 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit92 (r3497 m) (Seeds.swap_first h45) (Seeds.swap_last h14) (Seeds.swap_last h31) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h29))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit92 (r2127 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h14)) h140 (Seeds.swap_last h63))
    (fun h141 => ctx.cL74 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => ctx.cL5 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h126)) h121)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.six5 (r540 m) (Seeds.swap_last (Seeds.swap_first h130)) h14 (Seeds.swap_first h63) (Seeds.swap_last h7) (Seeds.swap_last h66) (Seeds.swap_last h31))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1632 (_ctx : Inputs G) (m : Model G) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.six29 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last h31) (Seeds.swap_first h29) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.six5 (r2882 m) h31 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h121) (Seeds.swap_first h183) (Seeds.swap_first h29) (Seeds.swap_first h45))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.five21 (r3206 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h70) (Seeds.swap_first h0))
    (fun h159 => Seeds.unit66 (r1879 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) h121)
    (fun h160 => t1632 ctx m h29 h31 h45 h63 h70 h83 h97 h121 h160)
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t1634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit92 (r2127 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h14)) h140 (Seeds.swap_last h63))
    (fun h141 => t1633 ctx m h0 h7 h14 h29 h31 h45 h63 h70 h83 h97 h121 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => t1634 ctx m h0 h7 h14 h29 h31 h45 h63 h70 h83 h97 h121 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch11 m
    (fun h66 => t1631 ctx m h0 h7 h14 h31 h63 h66 h121)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t1635 ctx m h0 h7 h14 h29 h31 h45 h63 h70 h83 h97 h121)
    (fun h71 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t1637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL89 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h121 (Seeds.swap_first h45))
    (fun h82 => t1630 ctx m h7 h14 h29 h31 h45 h63 h82 h97)
    (fun h83 => t1636 ctx m h0 h7 h14 h29 h31 h45 h63 h83 h97 h121)

theorem t1638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.six75 (r2966 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h97)) h83 (Seeds.swap_first h34) (Seeds.swap_first h29) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL203 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h160) (Seeds.swap_first h97) (Seeds.swap_first h181) (Seeds.swap_first h45))
    (fun h182 => t1638 ctx m h0 h7 h14 h29 h34 h45 h83 h97 h121 h182)
    (fun h183 => ctx.cL6 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67) (Seeds.swap_first h34))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.six49 (r3872 m) (Seeds.swap_last h29) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h34)) h121 (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => t1639 ctx m h0 h7 h14 h29 h34 h45 h63 h67 h83 h97 h121 h160)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t1641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit66 (r1879 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) h121)
    (fun h160 => t1640 ctx m h0 h7 h14 h29 h34 h45 h63 h83 h97 h121 h160)
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t1642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL89 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h121 (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t1641 ctx m h0 h7 h14 h29 h34 h45 h63 h83 h97 h121)

theorem t1643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1637 ctx m h0 h7 h14 h29 h31 h45 h63 h97 h121)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL20 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h34 => t1642 ctx m h0 h7 h14 h29 h34 h45 h63 h97 h121)
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t1644 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h97 : W97 m) (h121 : W121 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL89 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h121 (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h83 => Seeds.unit72 (r2775 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h14) h83 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h180))

theorem t1645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch30 m
    (fun h180 => t1644 ctx m h7 h14 h31 h45 h64 h97 h121 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL281 (r126 m) h7 h0 (Seeds.swap_last h14) h64 (Seeds.swap_first h29) (Seeds.swap_last h182))
    (fun h183 => Seeds.six5 (r2882 m) h31 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h121) (Seeds.swap_first h183) (Seeds.swap_first h29) (Seeds.swap_first h45))
    (fun h184 => Seeds.six71 (r3242 m) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h31) (Seeds.swap_first h45) (Seeds.swap_first h29) h14 (Seeds.swap_last h184) (Seeds.swap_last h7))
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL214 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h158) (Seeds.swap_last h7) h14)
    (fun h159 => Seeds.unit66 (r1879 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) h121)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.six5 (r3054 m) (Seeds.swap_last h34) (Seeds.swap_first h45) (Seeds.swap_last h184) (Seeds.swap_last h83) h161 (Seeds.swap_last (Seeds.swap_first h29)))

theorem t1647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h67 : W67 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit61 (r2791 m) (Seeds.swap_last h64) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h83)) h14)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL281 (r126 m) h7 h0 (Seeds.swap_last h14) h64 (Seeds.swap_first h29) (Seeds.swap_last h182))
    (fun h183 => ctx.cL6 (r3410 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67) (Seeds.swap_first h34))
    (fun h184 => t1646 ctx m h0 h7 h14 h29 h34 h45 h64 h83 h97 h121 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t1648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r1814 m) h64 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => t1647 ctx m h0 h7 h14 h29 h34 h45 h64 h67 h83 h97 h121)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit73 (r3400 m) h83 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h70 => ctx.cL20 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h71 => ctx.cL298 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h71 h34)

theorem t1649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h64 : W64 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL89 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h121 (Seeds.swap_first h45))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t1648 ctx m h0 h7 h14 h29 h34 h45 h64 h83 h97 h121)

theorem t1650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h64 : W64 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1645 ctx m h0 h7 h14 h29 h31 h45 h64 h97 h121)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL20 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h34 => t1649 ctx m h0 h7 h14 h29 h34 h45 h64 h97 h121)
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t1651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t1643 ctx m h0 h7 h14 h29 h45 h63 h97 h121)
    (fun h64 => t1650 ctx m h0 h7 h14 h29 h45 h64 h97 h121)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h45 : W45 m) (h97 : W97 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => t1651 ctx m h0 h7 h14 h29 h45 h97 h121)

theorem L189 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h45 : W45 m) (h97 : W97 m) (h121 : W121 m) : False :=
  t1652 ctx m h0 h7 h14 h45 h97 h121

theorem t1653 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h82 : W82 m) (h97 : W97 m) (h127 : W127 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit60 (r627 m) h82 h123 (Seeds.swap_first h160))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.five40 (r1952 m) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h82) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h31)))

theorem t1654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h82 : W82 m) (h97 : W97 m) (h127 : W127 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1653 ctx m h0 h7 h14 h31 h82 h97 h127 h141 h160)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h127 : W127 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit107 (r615 m) (Seeds.swap_last h158) (Seeds.swap_first h141) h97 (Seeds.swap_last h0) (Seeds.swap_first h82))
    (fun h159 => ctx.cL16 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 h141 (Seeds.swap_first h14))
    (fun h160 => t1654 ctx m h0 h7 h14 h82 h97 h127 h141 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit6 (r2576 m) h183 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h184 => ctx.cL117 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h47)) h184)
    (fun h185 => Seeds.unit80 (r1127 m) h129 (Seeds.swap_first h14) h185 (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_last h28))

theorem t1657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h28 => t1656 ctx m h0 h7 h14 h28 h33 h47 h82 h129 h141)
    (fun h29 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t1658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t1657 ctx m h0 h7 h14 h33 h47 h82 h97 h129 h141)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.five0 (r2532 m) h35 (Seeds.swap_last (Seeds.swap_first h129)) h47 (Seeds.swap_last (Seeds.swap_first h141)))

theorem t1659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h82 : W82 m) (h97 : W97 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.six39 (r2244 m) (Seeds.swap_last h7) h126 (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h47) (Seeds.swap_last h0))
    (fun h127 => t1655 ctx m h0 h7 h14 h47 h82 h97 h127 h141)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1658 ctx m h0 h7 h14 h47 h82 h97 h129 h141)
    (fun h130 => Seeds.six25 (r198 m) h82 (Seeds.swap_last h141) h7 (Seeds.swap_first h47) (Seeds.swap_last h14) (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h97 : W97 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => t1659 ctx m h0 h7 h14 h47 h82 h97 h141)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L130 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h97 : W97 m) (h141 : W141 m) : False :=
  t1660 ctx m h0 h7 h14 h47 h97 h141

theorem t1661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h81 : W81 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL7 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h99 (Seeds.swap_first h27))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL203 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h69 (Seeds.swap_first h138))
    (fun h70 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h71 => ctx.cL300 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 h99 (Seeds.swap_last h0) h14 h7)

theorem t1662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1661 ctx m h0 h7 h14 h27 h31 h81 h99 h138)
    (fun h82 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit100 (r2997 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h14))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h99 : W99 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r992 m) h127 h138 (Seeds.swap_first h180))
    (fun h181 => t1663 ctx m h0 h7 h14 h31 h47 h99 h125 h181)
    (fun h182 => Seeds.five37 (r4106 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h31) (Seeds.swap_last h127) (Seeds.swap_last h7))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.five36 (r3896 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h99) (Seeds.swap_first h0) (Seeds.swap_last h28))
    (fun h185 => Seeds.five21 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h185) h127 h14)

theorem t1665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h99 : W99 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h125 => t1664 ctx m h0 h7 h14 h28 h31 h47 h61 h99 h125 h127 h138 h158)

theorem t1666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1665 ctx m h0 h7 h14 h28 h31 h47 h61 h99 h127 h138 h158)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t1667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t1666 ctx m h0 h7 h14 h28 h31 h47 h99 h127 h138 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit72 (r4222 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h0) (Seeds.swap_first h28) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.five36 (r2724 m) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h27 => t1662 ctx m h0 h7 h14 h27 h31 h47 h99 h138)
    (fun h28 => t1667 ctx m h0 h7 h14 h28 h31 h47 h99 h127 h138)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t1669 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h130 : W130 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.six64 (r2216 m) h99 (Seeds.swap_last h26) (Seeds.swap_last h160) (Seeds.swap_last h185) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h27 => Seeds.unit82 (r4831 m) h14 h31 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit72 (r4222 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h0) (Seeds.swap_first h28) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t1670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h99 : W99 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL247 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 (Seeds.swap_first h0) (Seeds.swap_last h156) (Seeds.swap_first h31))
    (fun h157 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h158 => Seeds.six72 (r504 m) (Seeds.swap_first h158) (Seeds.swap_last h14) (Seeds.swap_last h66) h0 (Seeds.swap_first h130) (Seeds.swap_first h82) h7)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t1669 ctx m h0 h14 h31 h61 h66 h99 h125 h130 h160 h185)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h99 : W99 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL298 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h66) (Seeds.swap_last h125) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h181 => Seeds.five2 (r2210 m) h99 (Seeds.swap_first h31) h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t1670 ctx m h0 h7 h14 h31 h47 h61 h66 h82 h99 h125 h130 h138 h185)

theorem t1672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five2 (r266 m) h66 h31 h99 h81)
    (fun h82 => t1671 ctx m h0 h7 h14 h31 h47 h61 h66 h82 h99 h125 h130 h138)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1672 ctx m h0 h7 h14 h31 h47 h61 h66 h99 h125 h130 h138)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit100 (r2739 m) h66 (Seeds.swap_first h47) (Seeds.swap_first h63) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h64 => Seeds.unit66 (r879 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h64) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t1674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h69 : W69 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL203 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h69 (Seeds.swap_first h138))
    (fun h82 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t1673 ctx m h0 h7 h14 h31 h47 h66 h99 h125 h130 h138)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t1674 ctx m h0 h7 h14 h47 h69 h99 h138)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL300 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 h99 (Seeds.swap_last h0) h14 h7)

theorem t1676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h122 => ctx.cL143 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h47) h130 (Seeds.swap_first h31))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h125 => t1675 ctx m h0 h7 h14 h31 h47 h99 h125 h130 h138)

theorem t1677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t1668 ctx m h0 h7 h14 h31 h47 h99 h127 h138)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t1676 ctx m h0 h7 h14 h31 h47 h99 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h81 : W81 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL16 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h81 h99 (Seeds.swap_first h34))
    (fun h67 => ctx.cL20 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h99 h81)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL203 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h69 (Seeds.swap_first h138))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL8 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h99) (Seeds.swap_last h81))

theorem t1679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1678 ctx m h0 h7 h14 h34 h81 h99 h138)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h99 : W99 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1677 ctx m h0 h7 h14 h31 h47 h99 h138)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL20 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))
    (fun h34 => t1679 ctx m h0 h7 h14 h34 h47 h99 h138)
    (fun h35 => Seeds.unit6 (r2598 m) (Seeds.swap_last h99) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h47 : W47 m) (h99 : W99 m) (h138 : W138 m) : False :=
  t1680 ctx m h0 h7 h14 h47 h99 h138

theorem t1681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h125 : W125 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.six24 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h130) (Seeds.swap_first h180))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L220 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h125 : W125 m) (h130 : W130 m) (h180 : W180 m) : False :=
  t1681 ctx m h0 h7 h14 h125 h130 h180

theorem t1682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) (h130 : W130 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => ctx.cL195 m h0 h7 h46 h122 h181)
    (fun h182 => Seeds.five13 (r3966 m) (Seeds.swap_first h35) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h141) (Seeds.swap_last h122))
    (fun h183 => ctx.cL195 (r24 m) (Seeds.swap_last h0) h25 h46 (Seeds.swap_last h122) h183)
    (fun h184 => Seeds.five35 (r2532 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h184) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) h15)
    (fun h185 => ctx.cL28 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_first h122) h185 (Seeds.swap_first h62) h156)

theorem t1683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => ctx.cL263 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h62) h128)
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t1682 ctx m h0 h7 h15 h25 h35 h46 h62 h122 h130 h141 h156)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL22 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_last h62) h46 h15)
    (fun h33 => ctx.cL210 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h46 h33 h25)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t1683 ctx m h0 h7 h15 h25 h35 h46 h62 h122 h141 h156)

theorem t1685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t1684 ctx m h0 h7 h15 h25 h46 h62 h122 h141 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.five0 (r1766 m) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => ctx.cL247 (r24 m) (Seeds.swap_last h0) h25 h46 (Seeds.swap_last h122) h161)

theorem t1686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t1685 ctx m h0 h7 h15 h25 h46 h62 h122 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL247 m h0 h7 h46 h122 h143)

theorem t1687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t1686 ctx m h0 h7 h15 h25 h46 h62 h122)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L21 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h122 : W122 m) : False :=
  t1687 ctx m h0 h7 h15 h25 h46 h122

theorem L253 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h61 : W61 m) (h125 : W125 m) : False :=
  Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15)

theorem t1688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.unit60 (r3490 m) h42 h67 h127)
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => t1688 ctx m h0 h7 h15 h28 h35 h42 h97 h123 h127 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL45 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h185 => ctx.cL165 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_first h127) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h42))

theorem t1690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL11 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) h42 (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.six6 (r1610 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h35)) h130 h123 (Seeds.swap_first h0) h28 h67)
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL45 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h185 => t1690 ctx m h0 h7 h15 h28 h35 h42 h65 h97 h123 h130 h185)

theorem t1692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t1689 ctx m h0 h7 h15 h28 h35 h42 h65 h97 h123 h127)
    (fun h128 => ctx.cL115 m h0 h7 h28 h123 h128)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t1691 ctx m h0 h7 h15 h28 h35 h42 h65 h97 h123 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1693 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => t1692 ctx m h0 h7 h15 h28 h35 h42 h65 h97 h123)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.five3 (r2940 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)) h35)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL74 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 h46 h28)
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t1694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five36 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h15) (Seeds.swap_last h184) (Seeds.swap_first h127))
    (fun h185 => ctx.cL66 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_first h127) (Seeds.swap_last h185) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t1695 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => Seeds.unit66 (r2335 m) (Seeds.swap_first h66) (Seeds.swap_first h42) (Seeds.swap_last h140) (Seeds.swap_last h130))
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => Seeds.unit60 (r661 m) h35 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.six42 (r3248 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h143) (Seeds.swap_last h130) (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_first h15) (Seeds.swap_last h7))

theorem t1696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t1695 ctx m h0 h7 h15 h35 h42 h65 h66 h98 h123 h130 h185)
    (fun h43 => ctx.cL140 m h0 h7 h43 h123 h185)
    (fun h44 => Seeds.five3 (r2940 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)) h35)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL74 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 h46 h28)
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t1697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL248 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => t1696 ctx m h0 h7 h15 h28 h35 h65 h66 h98 h123 h130 h185)

theorem t1698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => t1697 ctx m h0 h7 h15 h28 h35 h65 h66 h98 h123 h130)
    (fun h67 => Seeds.six6 (r1610 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h35)) h130 h123 (Seeds.swap_first h0) h28 h67)
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t1694 ctx m h0 h7 h15 h65 h98 h123 h127)
    (fun h128 => ctx.cL115 m h0 h7 h28 h123 h128)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t1698 ctx m h0 h7 h15 h28 h35 h65 h98 h123 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t1693 ctx m h0 h7 h15 h28 h35 h65 h97 h123)
    (fun h98 => t1699 ctx m h0 h7 h15 h28 h35 h65 h98 h123)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t1701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1700 ctx m h0 h7 h15 h28 h35 h65 h123)

theorem L41 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h123 : W123 m) : False :=
  t1701 ctx m h0 h7 h15 h28 h35 h123

theorem t1702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h43 : W43 m) (h80 : W80 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit61 (r659 m) (Seeds.swap_first h15) h80 (Seeds.swap_last h7) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1703 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h82 : W82 m) (h96 : W96 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))

theorem t1704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h82 : W82 m) (h129 : W129 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t1703 ctx m h0 h7 h28 h35 h82 h96 h139)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit72 (r697 m) h15 (Seeds.swap_first h185) (Seeds.swap_last h139) (Seeds.swap_last h98) h7)
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L186 ctx, L189 ctx, L130 ctx, L277 ctx, L220 ctx, L21 ctx, L253 ctx, L41 ctx, t1702 ctx, t1704 ctx⟩

end SevenDirections.Checked.B20
