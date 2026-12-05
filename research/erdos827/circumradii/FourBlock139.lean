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

/-! Conditional deductions for the seven-point chord proof, block 140. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B139

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL530 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W138 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL548 : ∀ m : Model G, W0 m → W7 m → W99 m → W122 m → W130 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL325 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W159 m → False
  cL340 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W64 m → W120 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL376 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W121 m → W142 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL688 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W83 m → W180 m → False
  ct6259 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W44 m → W97 m → False
  cL664 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → W120 m → False
  cL489 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W120 m → W185 m → False
  cL549 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W81 m → W185 m → False
  cL545 : ∀ m : Model G, W0 m → W7 m → W29 m → W100 m → W120 m → W128 m → False
  cL666 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W138 m → W161 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL576 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W97 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL952 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W71 m → False
  cL833 : ∀ m : Model G, W0 m → W7 m → W29 m → W122 m → W128 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL985 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W139 m → False
  cL734 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W96 m → W131 m → False
  cL910 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W142 m → False
  cL773 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W65 m → W161 m → False
  cL843 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W139 m → W160 m → False
  cL1054 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W99 m → W138 m → False
  cL863 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W131 m → W143 m → False
  cL945 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W67 m → W120 m → False
  cL953 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W159 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL965 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W125 m → W180 m → False
  cL990 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W122 m → W129 m → False
  cL999 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W80 m → W143 m → False
  cL835 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W43 m → W82 m → W129 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1107 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W44 m → False
  cL1179 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W160 m → False
  cL1205 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W121 m → False
  cL1133 : ∀ m : Model G, W0 m → W7 m → W34 m → W45 m → W142 m → False
  cL1123 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W185 m → False
  cL1145 : ∀ m : Model G, W0 m → W8 m → W44 m → W99 m → W121 m → False
  cL1127 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → False
  cL1157 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W125 m → W143 m → False
  cL1190 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → W139 m → False
  cL1238 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W98 m → W120 m → False
  cL1094 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W83 m → False
  cL1141 : ∀ m : Model G, W0 m → W7 m → W26 m → W80 m → W96 m → W121 m → False
  cL1136 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W129 m → W138 m → W184 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  ct10792 : ∀ m : Model G, W0 m → W11 m → W29 m → W62 m → W66 m → W122 m → W182 m → False
  ct10796 : ∀ m : Model G, W0 m → W11 m → W29 m → W62 m → W67 m → W122 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1432 : ∀ m : Model G, W0 m → W11 m → W29 m → W182 m → False
  cL1325 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → False
  cL1544 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W83 m → False
  cL1549 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W83 m → False
  cL1335 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → False
  cL1296 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W160 m → False
  cL1598 : ∀ m : Model G, W0 m → W7 m → W25 m → W70 m → W131 m → False
  cL1330 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W81 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1383 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W138 m → False
  cL1592 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W138 m → False
  cL1448 : ∀ m : Model G, W0 m → W7 m → W26 m → W138 m → W156 m → False
  cL1445 : ∀ m : Model G, W0 m → W7 m → W26 m → W142 m → W159 m → False
  cL1402 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1579 : ∀ m : Model G, W0 m → W7 m → W27 m → W81 m → W100 m → False
  cL1551 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → False
  cL1245 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → False
  cL1495 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W143 m → False
  cL1259 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W101 m → False
  cL1528 : ∀ m : Model G, W0 m → W7 m → W28 m → W96 m → W125 m → False

theorem t10797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h78 : W78 m) (h101 : W101 m) (h122 : W122 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL549 (r182 m) h78 h62 (Seeds.swap_first h71) h0 (Seeds.swap_first h29) (Seeds.swap_first h156))
    (fun h157 => ctx.cL342 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => ctx.cL573 (r390 m) h62 h0 (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL507 (r876 m) h126 (Seeds.swap_first h0) h122 (Seeds.swap_first h14) h160 h182)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t10798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h78 : W78 m) (h101 : W101 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t10797 ctx m h0 h11 h14 h29 h62 h71 h78 h101 h122 h126 h182)
    (fun h127 => ctx.cL1157 (r4010 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h128 => ctx.cL36 (r3902 m) (Seeds.swap_first h182) (Seeds.swap_first h128) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h129 => Seeds.unit60 (r4248 m) (Seeds.swap_last h129) h11 h29)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t10799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h78 : W78 m) (h101 : W101 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r128 m) h13 h78)
    (fun h14 => t10798 ctx m h0 h11 h14 h29 h62 h71 h78 h101 h122 h182)
    (fun h15 => ctx.cL965 (r3900 m) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h62) h29)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.five3 (r876 m) (Seeds.swap_last h17) (Seeds.swap_last h11) (Seeds.swap_last h29) (Seeds.swap_last h71))

theorem t10800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h101 : W101 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => t10799 ctx m h0 h11 h29 h62 h71 h78 h101 h122 h182)
    (fun h79 => ctx.cL342 (r2916 m) (Seeds.swap_first h79) (Seeds.swap_first h11) (Seeds.swap_first h29) h0)
    (fun h80 => ctx.cL1248 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h81 => Seeds.unit0 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL573 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h71 h83)

theorem t10801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.five13 (r1836 m) (Seeds.swap_last h11) (Seeds.swap_last h182) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h71)) h96)
    (fun h97 => ctx.cL342 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h11) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit74 (r2870 m) (Seeds.swap_first h98) (Seeds.swap_last h62) (Seeds.swap_first h182) (Seeds.swap_last h11))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t10800 ctx m h0 h11 h29 h62 h71 h101 h122 h182)

theorem t10802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.ct10792 m h0 h11 h29 h62 h66 h122 h182)
    (fun h67 => ctx.ct10796 m h0 h11 h29 h62 h67 h122 h182)
    (fun h68 => ctx.cL20 (r3900 m) (Seeds.swap_first h182) (Seeds.swap_first h68) (Seeds.swap_first h62))
    (fun h69 => Seeds.unit60 (r4254 m) (Seeds.swap_last h69) (Seeds.swap_last h11) (Seeds.swap_last h29))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => t10801 ctx m h0 h11 h29 h62 h71 h122 h182)

theorem t10803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h62 : W62 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => ctx.cL329 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h11) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h121 => ctx.cL329 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h122 => t10802 ctx m h0 h11 h29 h62 h122 h182)
    (fun h123 => Seeds.unit6 (r1728 m) (Seeds.swap_last h123) h11 h29)
    (fun h124 => Seeds.unit0 (r1806 m) h11 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t10804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => ctx.cL329 (r1494 m) (Seeds.swap_last (Seeds.swap_first h60)) h11 h0 (Seeds.swap_first h29))
    (fun h61 => ctx.cL329 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_first h11))
    (fun h62 => t10803 ctx m h0 h11 h29 h62 h182)
    (fun h63 => Seeds.unit6 (r1734 m) (Seeds.swap_last h63) (Seeds.swap_last h11) (Seeds.swap_last h29))
    (fun h64 => Seeds.unit0 (r1830 m) (Seeds.swap_last h11) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L1432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h11 : W11 m) (h29 : W29 m) (h182 : W182 m) : False :=
  t10804 ctx m h0 h11 h29 h182

theorem t10805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL530 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h138) (Seeds.swap_last h180) (Seeds.swap_first h0))
    (fun h181 => ctx.cL525 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h83) (Seeds.swap_first h138) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h182 => ctx.cL576 (r4158 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h138) (Seeds.swap_first h83) (Seeds.swap_first h14))
    (fun h183 => ctx.cL1248 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h100 h183)
    (fun h184 => Seeds.unit60 (r2091 m) h184 (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h185 => ctx.cL548 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h185) h46 h7)

theorem t10806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t10805 ctx m h0 h7 h14 h27 h31 h46 h61 h69 h83 h100 h138 h161)
    (fun h62 => ctx.cL203 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h62) h14)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL1058 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h83) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h138)) h64)
    (fun h65 => ctx.cL488 m h0 h7 h14 h27 h46 h65)

theorem t10807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL376 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_last h157) h7 h27)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL325 m h0 h7 h14 h27 h46 h159)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t10806 ctx m h0 h7 h14 h27 h31 h46 h69 h83 h100 h138 h161)

theorem t10808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h69 : W69 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1094 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h69 h46 (Seeds.swap_first h100))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL142 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h69) h81 (Seeds.swap_last h138))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t10807 ctx m h0 h7 h14 h27 h31 h46 h69 h83 h100 h138)

theorem t10809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1248 (r26 m) (Seeds.swap_last h0) h31 h14 h66)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t10808 ctx m h0 h7 h14 h27 h31 h46 h69 h100 h138)
    (fun h70 => ctx.cL734 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h138 h70)
    (fun h71 => Seeds.unit60 (r2101 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem t10810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h100 : W100 m) : False :=
  branch23 m
    (fun h138 => t10809 ctx m h0 h7 h14 h27 h31 h46 h100 h138)
    (fun h139 => ctx.cL985 m h0 h7 h14 h27 h46 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL66 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) h27 (Seeds.swap_first h0))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t10811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h97 => ctx.cL342 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h46 h97)
    (fun h98 => ctx.cL12 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h98)) h27)
    (fun h99 => ctx.cL20 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h100 => t10810 ctx m h0 h7 h14 h27 h31 h46 h100)
    (fun h101 => ctx.cL20 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t10812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t10811 ctx m h0 h7 h14 h27 h31 h46)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem L1325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) : False :=
  t10812 ctx m h0 h7 h14 h27 h46

theorem t10813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h83 : W83 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)
    (fun h123 => ctx.cL360 m h0 h7 h16 h83 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h83 : W83 m) : False :=
  t10813 ctx m h0 h7 h16 h25 h83

theorem t10814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h44 : W44 m) (h83 : W83 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL833 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h83) h44 h25)
    (fun h16 => ctx.cL1107 m h0 h7 h16 h25 h44)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L1549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h44 : W44 m) (h83 : W83 m) : False :=
  t10814 ctx m h0 h7 h25 h44 h83

theorem t10815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h62 : W62 m) (h81 : W81 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL21 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_first h81) (Seeds.swap_last h25) h47 (Seeds.swap_first h122))
    (fun h123 => L1432 ctx (r1734 m) (Seeds.swap_last h123) (Seeds.swap_first h62) (Seeds.swap_first h0) (Seeds.swap_last h47))
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t10816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h81 : W81 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t10815 ctx m h0 h7 h25 h47 h62 h81)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL376 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 h47 (Seeds.swap_last h25))

theorem L1335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h81 : W81 m) : False :=
  t10816 ctx m h0 h7 h25 h47 h81

theorem t10817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h64 : W64 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL833 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_first h64) (Seeds.swap_first h123) h160)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h64 : W64 m) (h160 : W160 m) : False :=
  t10817 ctx m h0 h7 h25 h64 h160

theorem t10818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h70 : W70 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => L1432 ctx (r1110 m) h122 (Seeds.swap_first h7) (Seeds.swap_first h25) (Seeds.swap_last h70))
    (fun h123 => ctx.cL806 (r246 m) h25 (Seeds.swap_last h0) h70 (Seeds.swap_first h123) h131)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h70 : W70 m) (h131 : W131 m) : False :=
  t10818 ctx m h0 h7 h25 h70 h131

theorem t10819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL666 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h26 h0 h63)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL1205 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h44) (Seeds.swap_first h81) (Seeds.swap_last h0))

theorem t10820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL1133 (r722 m) (Seeds.swap_first h0) h15 h26 h44 h81)
    (fun h16 => t10819 ctx m h0 h7 h16 h26 h44 h81)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L1330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) : False :=
  t10820 ctx m h0 h7 h26 h44 h81

theorem t10821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL690 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h64 => ctx.cL119 (r126 m) h7 h0 h64 h44 (Seeds.swap_first h159))
    (fun h65 => ctx.cL545 (r126 m) h7 h0 (Seeds.swap_first h65) h101 (Seeds.swap_last (Seeds.swap_first h120)) h142)

theorem t10822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h120 : W120 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL945 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_first h159))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => ctx.cL953 m h0 h7 h26 h44 h100 h159)
    (fun h101 => t10821 ctx m h0 h7 h26 h44 h101 h120 h142 h159)

theorem t10823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t10822 ctx m h0 h7 h26 h44 h120 h142 h159)
    (fun h121 => ctx.cL863 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t10824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t10823 ctx m h0 h7 h26 h44 h142 h159)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h159 : W159 m) : False :=
  t10824 ctx m h0 h7 h26 h44 h159

theorem t10825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit83 (r3491 m) (Seeds.swap_first h138) h69 (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cK69 m h0 h7 h26 h64 h125)

theorem t10826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t10825 ctx m h0 h7 h26 h64 h69 h138)
    (fun h65 => ctx.cL927 m h0 h7 h26 h65 h138)

theorem L1383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h138 : W138 m) : False :=
  t10826 ctx m h0 h7 h26 h69 h138

theorem t10827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL667 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) h138 (Seeds.swap_last h64) (Seeds.swap_last h82))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL340 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)

theorem t10828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL139 m h0 h7 h26 h63 h82 h138)
    (fun h64 => t10827 ctx m h0 h7 h26 h64 h82 h138)
    (fun h65 => ctx.cL927 m h0 h7 h26 h65 h138)

theorem L1592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h138 : W138 m) : False :=
  t10828 ctx m h0 h7 h26 h82 h138

theorem t10829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL247 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h0)) h138 (Seeds.swap_first h7))

theorem L1448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h138 : W138 m) (h156 : W156 m) : False :=
  t10829 ctx m h0 h7 h26 h138 h156

theorem t10830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => L1351 ctx m h0 h7 h26 h44 h159)
    (fun h45 => ctx.cL160 m h0 h7 h45 h142 h159)
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L1445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h142 : W142 m) (h159 : W159 m) : False :=
  t10830 ctx m h0 h7 h26 h142 h159

theorem t10831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cK74 m h0 h7 h27 h65 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h138 : W138 m) : False :=
  t10831 ctx m h0 h7 h27 h65 h138

theorem t10832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL753 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 (Seeds.swap_last h185))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cK74 m h0 h7 h27 h65 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h185 : W185 m) : False :=
  t10832 ctx m h0 h7 h27 h65 h185

theorem t10833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h46 : W46 m) (h81 : W81 m) (h100 : W100 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1157 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 h17 h46 (Seeds.swap_first h100))
    (fun h62 => ctx.cL163 (r2912 m) (Seeds.swap_first h62) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h46)) h0 h17)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL34 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h27))

theorem t10834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h46 : W46 m) (h81 : W81 m) (h100 : W100 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => L1325 ctx m h0 h7 h14 h27 h46)
    (fun h15 => ctx.cL573 (r1872 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h16 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => t10833 ctx m h0 h7 h17 h27 h46 h81 h100)

theorem t10835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h81 : W81 m) (h100 : W100 m) : False :=
  branch7 m
    (fun h42 => ctx.cL16 (r782 m) (Seeds.swap_first h42) h27 (Seeds.swap_first h100) (Seeds.swap_first h81))
    (fun h43 => ctx.cL160 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h43 h100 h81)
    (fun h44 => ctx.cL15 (r3674 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h100) h27 (Seeds.swap_last h7))
    (fun h45 => ctx.cL20 (r1094 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h46 => t10834 ctx m h0 h7 h27 h46 h81 h100)
    (fun h47 => ctx.cL20 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))

theorem L1579 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h81 : W81 m) (h100 : W100 m) : False :=
  t10835 ctx m h0 h7 h27 h81 h100

theorem t10836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h70 : W70 m) (h97 : W97 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch20 m
    (fun h120 => ctx.cL664 m h0 h7 h28 h44 h97 h120)
    (fun h121 => ctx.cL548 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h7) h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit100 (r221 m) h16 h124 h44 (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h125 => ctx.cL1238 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) h125 (Seeds.swap_last h28) (Seeds.swap_last h70))

theorem t10837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => t10836 ctx m h0 h7 h16 h28 h44 h70 h97 h126 h142)
    (fun h127 => ctx.cL835 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h31) (Seeds.swap_last h97) (Seeds.swap_first h70) (Seeds.swap_last h127) h28)
    (fun h128 => ctx.cL465 m h0 h7 h44 h97 h128)
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => ctx.cL1123 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h81) h0 (Seeds.swap_last h28))

theorem t10838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h97 : W97 m) : False :=
  branch26 m
    (fun h156 => ctx.cK74 (r1020 m) h156 (Seeds.swap_last h28) (Seeds.swap_last h35) (Seeds.swap_first h44) (Seeds.swap_first h97))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL990 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h35) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h158)) h7 h28)
    (fun h159 => ctx.cL688 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h7) h16)
    (fun h160 => ctx.cL1179 m h0 h7 h28 h44 h160)
    (fun h161 => ctx.cL664 (r444 m) (Seeds.swap_last h97) (Seeds.swap_last h44) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h161))

theorem t10839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t10837 ctx m h0 h7 h16 h28 h31 h44 h70 h81 h97 h142)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL1190 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h33) (Seeds.swap_last h97) h7 h28)
    (fun h34 => Seeds.unit52 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h97) h28)
    (fun h35 => t10838 ctx m h0 h7 h16 h28 h35 h44 h97)

theorem t10840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h81 : W81 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r1808 m) h81 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h67 => ctx.cL910 m h0 h7 h16 h28 h67 h142)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL952 (r444 m) (Seeds.swap_last h97) (Seeds.swap_last h44) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h69))
    (fun h70 => t10839 ctx m h0 h7 h16 h28 h44 h70 h81 h97 h142)
    (fun h71 => ctx.cL952 m h0 h7 h28 h44 h71)

theorem t10841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t10840 ctx m h0 h7 h16 h28 h44 h81 h97 h142)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t10842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.ct6259 m h0 h7 h15 h28 h44 h97)
    (fun h16 => t10841 ctx m h0 h7 h16 h28 h44 h97 h142)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t10843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t10842 ctx m h0 h7 h28 h44 h97 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L1551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) : False :=
  t10843 ctx m h0 h7 h28 h44 h97

theorem t10844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h125 : W125 m) : False :=
  t10844 ctx m h0 h7 h28 h67 h125

theorem t10845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL714 (r170 m) (Seeds.swap_last h7) h79 h63 (Seeds.swap_first h15) h42 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL859 (r852 m) h15 (Seeds.swap_first h0) h129 (Seeds.swap_first h143) h28 h79)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL1136 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h0))

theorem t10846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t10845 ctx m h0 h7 h15 h28 h42 h63 h70 h79 h143 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL329 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h70) (Seeds.swap_first h79))
    (fun h184 => ctx.cL489 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h184) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h15)) h63 (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t10847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1127 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h70 h28)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t10846 ctx m h0 h7 h15 h28 h42 h63 h70 h79 h143)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => ctx.cL321 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h42 (Seeds.swap_first h15) h70)

theorem t10848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t10847 ctx m h0 h7 h15 h28 h42 h70 h79 h143)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cK74 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) h46 (Seeds.swap_last h143))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t10849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h80 : W80 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL561 (r1262 m) h158 (Seeds.swap_last h127) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h159 => ctx.cL1054 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h160 => ctx.cL37 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 h70 (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t10850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h70 : W70 m) (h80 : W80 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL342 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h120))
    (fun h121 => ctx.cL11 (r2312 m) (Seeds.swap_first h121) h131 (Seeds.swap_last (Seeds.swap_first h32)) h143)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL11 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h131))
    (fun h125 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t10851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h80 : W80 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1127 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h70 h28)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t10850 ctx m h0 h7 h28 h32 h63 h70 h80 h131 h143)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => Seeds.unit60 (r648 m) h65 h131 h143)

theorem t10852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t10849 ctx m h0 h7 h15 h28 h32 h70 h80 h127 h143)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL143 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_last h7) h143 h32 (Seeds.swap_first h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t10851 ctx m h0 h7 h15 h28 h32 h70 h80 h131 h143)

theorem t10853 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL93 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143))
    (fun h181 => L1245 ctx (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last h181) (Seeds.swap_first h35) (Seeds.swap_last h65))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t10854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h70 : W70 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1127 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h70 h28)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.five21 (r4104 m) (Seeds.swap_first h143) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h28) (Seeds.swap_last h63))
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => t10853 ctx m h7 h28 h35 h65 h70 h80 h143)

theorem t10855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h70 : W70 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL773 (r26 m) (Seeds.swap_last h0) h31 h28 h7 h70 (Seeds.swap_first h143))
    (fun h32 => t10852 ctx m h0 h7 h15 h28 h32 h70 h80 h143)
    (fun h33 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t10854 ctx m h0 h7 h15 h28 h35 h70 h80 h143)

theorem t10856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h70 : W70 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t10848 ctx m h0 h7 h15 h28 h70 h79 h143)
    (fun h80 => t10855 ctx m h0 h7 h15 h28 h70 h80 h143)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t10857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL327 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h7 h16 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h70))
    (fun h121 => ctx.cL866 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h143 (Seeds.swap_first h79))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h125 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t10858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL241 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h42 (Seeds.swap_first h16) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL866 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h143 (Seeds.swap_first h79))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t10859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL843 (r782 m) (Seeds.swap_first h42) h28 h7 h16 (Seeds.swap_last h61) (Seeds.swap_first h70))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t10857 ctx m h0 h7 h16 h28 h42 h63 h70 h79 h143)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => t10858 ctx m h0 h7 h16 h28 h42 h65 h79 h143)

theorem t10860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h70 : W70 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t10859 ctx m h0 h7 h16 h28 h42 h70 h79 h143)
    (fun h80 => ctx.cL999 m h0 h7 h16 h28 h42 h80 h143)
    (fun h81 => ctx.cK74 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h16)) h42)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t10861 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h70 : W70 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL654 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h81 => ctx.cL1141 (r3414 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t10862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h70 : W70 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1145 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_first h70) h143)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL667 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h143) (Seeds.swap_last h43) (Seeds.swap_first h70) (Seeds.swap_first h7) h63)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => t10861 ctx m h7 h16 h28 h43 h65 h70 h143)

theorem t10863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t10860 ctx m h0 h7 h16 h28 h42 h70 h143)
    (fun h43 => t10862 ctx m h0 h7 h16 h28 h43 h70 h143)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t10864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => t10856 ctx m h0 h7 h15 h28 h70 h143)
    (fun h16 => t10863 ctx m h0 h7 h16 h28 h70 h143)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L1495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h143 : W143 m) : False :=
  t10864 ctx m h0 h7 h28 h70 h143

theorem L1259 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h101 : W101 m) : False :=
  Seeds.five7 (r3686 m) (Seeds.swap_first h101) (Seeds.swap_first h82) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0)

theorem t10865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h96 : W96 m) (h125 : W125 m) : False :=
  t10865 ctx m h0 h7 h28 h96 h125

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1432 ctx, L1325 ctx, L1544 ctx, L1549 ctx, L1335 ctx, L1296 ctx, L1598 ctx, L1330 ctx, L1351 ctx, L1383 ctx, L1592 ctx, L1448 ctx, L1445 ctx, L1402 ctx, L1513 ctx, L1579 ctx, L1551 ctx, L1245 ctx, L1495 ctx, L1259 ctx, L1528 ctx⟩

end SevenDirections.Checked.B139
