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
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 75. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B74

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL96 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W69 m → W96 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL148 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W100 m → W159 m → False
  cL131 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W47 m → W100 m → W158 m → False
  cL170 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W71 m → W126 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL196 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W141 m → W156 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL348 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → W80 m → False
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL546 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W44 m → W185 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W184 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL676 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W181 m → False
  cL475 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W124 m → W126 m → False
  cL519 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W83 m → W126 m → False
  cL376 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W121 m → W142 m → False
  ct5846 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W121 m → W141 m → W183 m → False
  ct5860 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W121 m → W141 m → W183 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL513 : ∀ m : Model G, W0 m → W7 m → W16 m → W124 m → W126 m → W180 m → False
  cL315 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W156 m → False
  cL352 : ∀ m : Model G, W0 m → W7 m → W25 m → W66 m → W80 m → W97 m → False
  cL567 : ∀ m : Model G, W0 m → W7 m → W25 m → W70 m → W101 m → W156 m → False
  cL628 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W63 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL543 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W67 m → W139 m → False
  cL323 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W81 m → False
  cL426 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W47 m → W141 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL652 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W66 m → W80 m → False
  ct5928 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W79 m → W126 m → False
  ct5937 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W34 m → W79 m → W126 m → False

theorem t5861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h121 : W121 m) (h141 : W141 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.ct5846 m h0 h7 h16 h63 h121 h141 h183)
    (fun h64 => ctx.ct5860 m h0 h7 h16 h64 h121 h141 h183)
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem L525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h121 : W121 m) (h141 : W141 m) (h183 : W183 m) : False :=
  t5861 ctx m h0 h7 h16 h121 h141 h183

theorem t5862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL105 m h0 h7 h16 h61 h70 h124 h126)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL298 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_first h126) (Seeds.swap_last h65) h0 (Seeds.swap_last (Seeds.swap_first h16)))

theorem t5863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h124 : W124 m) (h126 : W126 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL475 m h0 h7 h16 h67 h124 h126)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t5862 ctx m h0 h7 h16 h70 h124 h126 h180)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h124 : W124 m) (h126 : W126 m) (h180 : W180 m) : False :=
  t5863 ctx m h0 h7 h16 h124 h126 h180

theorem t5864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h131 : W131 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL96 (r1022 m) h156 (Seeds.swap_last h122) h131 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) (Seeds.swap_last h16))
    (fun h123 => ctx.cL294 (r1992 m) (Seeds.swap_last h82) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h123) h0)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h82 : W82 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.six39 (r2244 m) (Seeds.swap_last h7) h126 (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h47) (Seeds.swap_last h0))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => t5864 ctx m h0 h7 h16 h25 h47 h82 h131 h141 h156)

theorem t5866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h82 : W82 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL148 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h15 h82 h141)
    (fun h16 => t5865 ctx m h0 h7 h16 h25 h32 h47 h82 h141 h156)
    (fun h17 => ctx.cL15 (r1448 m) (Seeds.swap_first h7) h17 h47 h25)

theorem t5867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h32 : W32 m) (h47 : W47 m) (h82 : W82 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h139 => ctx.cL331 (r24 m) (Seeds.swap_last h0) h25 h82 h156 h139)
    (fun h140 => ctx.cL131 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h47 h82 h140)
    (fun h141 => t5866 ctx m h0 h7 h25 h32 h47 h82 h141 h156)
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t5868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t5867 ctx m h0 h7 h25 h32 h47 h82 h156)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => ctx.cL15 (r2168 m) (Seeds.swap_first h25) h35 h47 h7)

theorem L315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h156 : W156 m) : False :=
  t5868 ctx m h0 h7 h25 h47 h82 h156

theorem t5869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL465 (r1862 m) h181 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h97))
    (fun h16 => Seeds.six24 (r2526 m) h65 (Seeds.swap_last h80) (Seeds.swap_first h97) h16 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h17 => Seeds.five35 (r1598 m) h123 (Seeds.swap_last h17) (Seeds.swap_last h65) (Seeds.swap_first h80) (Seeds.swap_first h97))

theorem t5870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => t5869 ctx m h0 h7 h25 h65 h80 h97 h123 h181)
    (fun h182 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h183 => ctx.cL20 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h97) (Seeds.swap_first h66))
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => ctx.cL20 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h66)))

theorem t5871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => t5870 ctx m h0 h7 h25 h65 h66 h80 h97 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t5872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit6 (r1814 m) h64 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h65 => t5871 ctx m h0 h7 h25 h65 h66 h80 h97)

theorem L352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) : False :=
  t5872 ctx m h0 h7 h25 h66 h80 h97

theorem t5873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h70 : W70 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.five6 (r120 m) h0 h7 h70 h101 h122)
    (fun h123 => ctx.cL195 (r126 m) h7 h0 h70 h123 h156)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h70 : W70 m) (h101 : W101 m) (h156 : W156 m) : False :=
  t5873 ctx m h0 h7 h25 h70 h101 h156

theorem t5874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h138 : W138 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL331 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL319 (r3296 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h46))

theorem t5875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => t5874 ctx m h0 h7 h26 h32 h46 h63 h138 h161 h181)
    (fun h139 => ctx.cL236 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h99 : W99 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h121 => ctx.cL143 (r2594 m) (Seeds.swap_last h99) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h7))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six49 (r3984 m) h7 h125 (Seeds.swap_first h182) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h99))

theorem t5877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t5875 ctx m h0 h7 h26 h32 h46 h63 h161 h181)
    (fun h182 => t5876 ctx m h0 h7 h26 h46 h99 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => ctx.cL157 m h0 h7 h26 h46 h161 h184)
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t5878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h156) h26)
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t5877 ctx m h0 h7 h26 h32 h46 h63 h99 h161)

theorem t5879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) : False :=
  branch16 m
    (fun h96 => ctx.cL452 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_last h7))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t5878 ctx m h0 h7 h26 h32 h46 h63 h99)
    (fun h100 => ctx.cL36 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h46 h100)
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem L628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) : False :=
  t5879 ctx m h0 h7 h26 h32 h46 h63

theorem t5880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h61 : W61 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit59 (r1543 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h7) (Seeds.swap_last h125) h17 h61)

theorem t5881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t5876 ctx m h0 h7 h26 h46 h99 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => ctx.cL157 m h0 h7 h26 h46 h161 h184)
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t5882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5880 ctx m h0 h7 h17 h26 h61 h99 h161)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => L628 ctx m h0 h7 h26 h32 h46 h63)
    (fun h64 => t5881 ctx m h0 h7 h26 h32 h46 h64 h99 h161)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t5883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h156) h26)
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t5882 ctx m h0 h7 h17 h26 h32 h46 h99 h161)

theorem t5884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL319 m h0 h7 h15 h26 h32 h99)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t5883 ctx m h0 h7 h17 h26 h32 h46 h99)

theorem L542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) : False :=
  t5884 ctx m h0 h7 h26 h32 h46 h99

theorem t5885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.five37 (r3966 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h42) (Seeds.swap_last h64))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL209 (r722 m) (Seeds.swap_first h0) h15 h32 h45 h131 h121)
    (fun h46 => ctx.cL448 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h26) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL448 (r2312 m) (Seeds.swap_first h121) h131 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h161) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL415 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h131) (Seeds.swap_last h141) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit111 (r2770 m) h100 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h42) (Seeds.swap_first h121) h66 (Seeds.swap_last h141))
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t5887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.six11 (r2930 m) (Seeds.swap_last h0) h66 h138 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h7))
    (fun h139 => ctx.cL94 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_last h121) (Seeds.swap_last h16) (Seeds.swap_first h32) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit6 (r2678 m) h131 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => t5886 ctx m h0 h16 h26 h32 h42 h66 h121 h131 h141 h161)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t5887 ctx m h0 h7 h16 h26 h32 h42 h64 h66 h121 h131 h161)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL464 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h45) (Seeds.swap_first h131) (Seeds.swap_first h161) h64)
    (fun h46 => ctx.cL448 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h26) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t5885 ctx m h0 h15 h26 h32 h64 h121 h131 h161)
    (fun h16 => t5888 ctx m h0 h7 h16 h26 h32 h64 h66 h121 h131 h161)
    (fun h17 => Seeds.unit61 (r678 m) h17 h0 h66 (Seeds.swap_last h131) (Seeds.swap_last h121))

theorem t5890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t5889 ctx m h0 h7 h26 h32 h64 h66 h121 h131 h161)

theorem t5891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h66 : W66 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h121 => t5890 ctx m h0 h7 h26 h32 h64 h66 h121 h131)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h99 : W99 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => ctx.cL138 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h99 (Seeds.swap_last h0) (Seeds.swap_last h42) h7)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.six12 (r3396 m) (Seeds.swap_first h131) (Seeds.swap_last h7) h161 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => ctx.cL448 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h26) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL465 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_last h79) h7 (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h80 => Seeds.six25 (r804 m) h32 (Seeds.swap_last h67) (Seeds.swap_first h0) (Seeds.swap_first h131) h16 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL281 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 h121 h32)
    (fun h83 => ctx.cL342 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h83) h7)

theorem t5894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h100 : W100 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.five37 (r3966 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h42) (Seeds.swap_last h64))
    (fun h16 => t5893 ctx m h0 h7 h16 h32 h64 h67 h121 h131 h161)
    (fun h17 => Seeds.unit111 (r1422 m) (Seeds.swap_last (Seeds.swap_first h42)) h26 (Seeds.swap_first h100) h121 (Seeds.swap_last (Seeds.swap_first h17)) h64)

theorem t5895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h100 : W100 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t5894 ctx m h0 h7 h26 h32 h42 h64 h67 h100 h121 h131 h161)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL415 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h100 (Seeds.swap_last h0) h64 h45)
    (fun h46 => ctx.cL448 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_first h26) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t5892 ctx m h0 h7 h26 h32 h64 h67 h99 h121 h131 h161)
    (fun h100 => t5895 ctx m h0 h7 h26 h32 h64 h67 h100 h121 h131 h161)
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t5897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL297 (r870 m) h120 (Seeds.swap_first h0) h131 h161 (Seeds.swap_last h64) (Seeds.swap_first h67))
    (fun h121 => t5896 ctx m h0 h7 h26 h32 h64 h67 h121 h131 h161)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h67 : W67 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => ctx.cL342 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t5897 ctx m h0 h7 h26 h32 h64 h67 h131 h161)

theorem t5899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h131 : W131 m) : False :=
  branch11 m
    (fun h66 => t5891 ctx m h0 h7 h26 h32 h64 h66 h131)
    (fun h67 => t5898 ctx m h0 h7 h26 h32 h64 h67 h131)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.five7 (r3240 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h32) (Seeds.swap_first h69) h131)
    (fun h70 => Seeds.five0 (r3386 m) (Seeds.swap_first h26) (Seeds.swap_first h64) (Seeds.swap_first h32) (Seeds.swap_first h70))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem L498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h131 : W131 m) : False :=
  t5899 ctx m h0 h7 h26 h32 h64 h131

theorem t5900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h99 : W99 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => ctx.cL138 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h99 (Seeds.swap_last h0) (Seeds.swap_last h42) h7)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => L542 ctx m h0 h7 h26 h32 h46 h99)
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t5901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t5900 ctx m h0 h7 h26 h32 h67 h99 h139)
    (fun h100 => ctx.cL546 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h100 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h139))
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem L543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h139 : W139 m) : False :=
  t5901 ctx m h0 h7 h26 h32 h67 h139

theorem t5902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h81 : W81 m) : False :=
  branch11 m
    (fun h66 => ctx.cL519 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h67 => ctx.cL21 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 h67 h44)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL547 m h0 h7 h26 h44 h71)

theorem t5903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h81 : W81 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t5902 ctx m h0 h7 h15 h26 h34 h44 h81)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h81 : W81 m) : False :=
  t5903 ctx m h0 h7 h26 h34 h44 h81

theorem t5904 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six25 (r1806 m) (Seeds.swap_first h79) h47 h141 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t5904 ctx m h0 h7 h14 h26 h34 h47 h141)
    (fun h15 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h141 : W141 m) : False :=
  t5905 ctx m h0 h7 h26 h34 h47 h141

theorem t5906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h81 : W81 m) (h96 : W96 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five21 (r3780 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h182) (Seeds.swap_last h121) h7)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))

theorem t5907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL714 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h47 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5906 ctx m h0 h7 h26 h34 h65 h81 h96 h121 h160)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five13 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h34)) h42)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit74 (r1430 m) (Seeds.swap_first h44) h26 (Seeds.swap_first h160) (Seeds.swap_last h65))
    (fun h45 => ctx.cL196 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_first h160) h26 h7 h121)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t5907 ctx m h0 h7 h14 h26 h34 h47 h65 h96 h121 h160)

theorem t5909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five13 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h34)) h42)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit74 (r1430 m) (Seeds.swap_first h44) h26 (Seeds.swap_first h160) (Seeds.swap_last h65))
    (fun h45 => ctx.cL24 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h160) (Seeds.swap_last h45) (Seeds.swap_last h15) (Seeds.swap_last h121))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL592 (r852 m) h15 (Seeds.swap_first h0) h121 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h160))

theorem t5910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t5908 ctx m h0 h7 h14 h26 h34 h65 h96 h121 h160)
    (fun h15 => t5909 ctx m h0 h15 h26 h34 h65 h121 h160)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL455 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) h96 (Seeds.swap_last h7) h34 h17)

theorem t5911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cL12 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) h98 (Seeds.swap_last h181))
    (fun h67 => ctx.cL68 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h67) (Seeds.swap_last h129) h0 h65)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL211 (r126 m) h7 h0 (Seeds.swap_first h65) h71 h34 h121)

theorem t5912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL145 (r992 m) h121 h126 h160 (Seeds.swap_first h14) h181)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t5911 ctx m h0 h7 h14 h34 h65 h98 h121 h129 h181)
    (fun h130 => Seeds.six74 (r4082 m) (Seeds.swap_last h121) (Seeds.swap_last h0) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h7) (Seeds.swap_first h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t5913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => t5912 ctx m h0 h7 h14 h34 h65 h98 h121 h160 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.six74 (r198 m) (Seeds.swap_first h121) (Seeds.swap_first h160) h98 (Seeds.swap_last h14) h0 (Seeds.swap_first h185) (Seeds.swap_last h26))

theorem t5914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit61 (r2092 m) h79 h17 (Seeds.swap_first h7) h45 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL86 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h121)) h65)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL676 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h83) h17)

theorem t5915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => t5914 ctx m h0 h7 h17 h26 h34 h45 h65 h98 h121 h160 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL659 (r126 m) h7 h0 h17 h34 h185)

theorem t5916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.five13 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h34)) h42)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit74 (r1430 m) (Seeds.swap_first h44) h26 (Seeds.swap_first h160) (Seeds.swap_last h65))
    (fun h45 => t5915 ctx m h0 h7 h17 h26 h34 h45 h65 h98 h121 h160)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.five2 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h26) h47 h17)

theorem t5917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h98 : W98 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t5913 ctx m h0 h7 h14 h26 h34 h65 h98 h121 h160)
    (fun h15 => ctx.cL266 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h98) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t5916 ctx m h0 h7 h17 h26 h34 h65 h98 h121 h160)

theorem t5918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t5910 ctx m h0 h7 h26 h34 h65 h96 h121 h160)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t5917 ctx m h0 h7 h26 h34 h65 h98 h121 h160)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t5919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL190 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h160) (Seeds.swap_last h0) (Seeds.swap_last h34))
    (fun h121 => t5918 ctx m h0 h7 h26 h34 h65 h121 h160)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h160 : W160 m) : False :=
  t5919 ctx m h0 h7 h26 h34 h65 h160

theorem t5920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h80 : W80 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL348 m h0 h7 h15 h26 h34 h80)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL318 (r200 m) (Seeds.swap_last h66) h80 h17 (Seeds.swap_last h7) (Seeds.swap_first h34) (Seeds.swap_last h26))

theorem L652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h80 : W80 m) : False :=
  t5920 ctx m h0 h7 h26 h34 h66 h80

theorem t5921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h121 : W121 m) (h126 : W126 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL573 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.six49 (r2304 m) h79 h140 h159 (Seeds.swap_first h69) (Seeds.swap_first h7) (Seeds.swap_last h34))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL170 m h0 h7 h14 h26 h34 h71 h126)

theorem t5922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h121 : W121 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t5921 ctx m h0 h7 h14 h26 h34 h79 h121 h126 h140 h159)
    (fun h160 => Seeds.unit6 (r2672 m) h160 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t5923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit82 (r4716 m) h7 h14 (Seeds.swap_first h42) (Seeds.swap_first h141) (Seeds.swap_first h79) (Seeds.swap_last h34))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL196 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h45) (Seeds.swap_first h160) h26 h7 h121)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => L426 ctx m h0 h7 h26 h34 h47 h141)

theorem t5924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit52 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) h126 (Seeds.swap_first h141))
    (fun h160 => t5923 ctx m h0 h7 h14 h26 h34 h79 h121 h141 h160)
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t5925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t5922 ctx m h0 h7 h14 h26 h34 h79 h121 h126 h140)
    (fun h141 => t5924 ctx m h0 h7 h14 h26 h34 h79 h121 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL333 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h34) (Seeds.swap_first h67))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL143 (r2412 m) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h125) h79 (Seeds.swap_first h140))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL170 m h0 h7 h14 h26 h34 h71 h126)

theorem t5927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t5926 ctx m h0 h7 h14 h26 h34 h79 h125 h126 h140)
    (fun h141 => ctx.cL240 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h126) (Seeds.swap_last h141) h7 h125)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t5925 ctx m h0 h7 h14 h26 h34 h79 h121 h126)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t5927 ctx m h0 h7 h14 h26 h34 h79 h125 h126)

theorem t5929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h121 : W121 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL233 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) h121 (Seeds.swap_first h7) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL276 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) h34 (Seeds.swap_last h160))
    (fun h99 => ctx.cL500 m h0 h7 h34 h99 h121)
    (fun h100 => ctx.cL281 (r62 m) h42 h26 h7 h34 (Seeds.swap_first h100) (Seeds.swap_last h126))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t5930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit72 (r3511 m) (Seeds.swap_last (Seeds.swap_first h7)) h34 (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h79))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.six37 (r878 m) h159 (Seeds.swap_first h0) (Seeds.swap_last h34) (Seeds.swap_last h17) h121 h126 (Seeds.swap_first h26))
    (fun h160 => t5929 ctx m h0 h7 h17 h26 h34 h42 h121 h126 h160)
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t5931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL242 (r1044 m) (Seeds.swap_last h156) (Seeds.swap_last h34) h126 h125 (Seeds.swap_last h140) h7)
    (fun h141 => ctx.cL376 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h34) (Seeds.swap_first h141) (Seeds.swap_first h42))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL115 (r2342 m) (Seeds.swap_first h156) h125 h126 h143 (Seeds.swap_first h42))

theorem t5932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL68 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_last h34) h26)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL50 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h141) (Seeds.swap_last h69) h79 (Seeds.swap_first h0) (Seeds.swap_first h34))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.six79 (r396 m) h79 (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h182) (Seeds.swap_last h7) h17 (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t5933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six7 (r1044 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h17)) h126 (Seeds.swap_last h140) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h141 => t5932 ctx m h0 h7 h17 h26 h34 h79 h125 h126 h141 h182)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t5934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => ctx.cL247 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_first h0))
    (fun h182 => t5933 ctx m h0 h7 h17 h26 h34 h42 h79 h125 h126 h160 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL659 (r126 m) h7 h0 h17 h34 h185)

theorem t5935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => t5931 ctx m h0 h7 h17 h26 h34 h42 h79 h125 h126 h156)
    (fun h157 => Seeds.unit72 (r3511 m) (Seeds.swap_last (Seeds.swap_first h7)) h34 (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h79))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t5934 ctx m h0 h7 h17 h26 h34 h42 h79 h125 h126 h160)
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t5936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t5930 ctx m h0 h7 h17 h26 h34 h42 h79 h121 h126)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t5935 ctx m h0 h7 h17 h26 h34 h42 h79 h125 h126)

theorem t5937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => t5936 ctx m h0 h7 h17 h26 h34 h42 h79 h126)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL671 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h126) h26 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h45 => Seeds.unit61 (r2092 m) h79 h17 (Seeds.swap_first h7) h45 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h7) (Seeds.swap_first h17))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L525 ctx, L513 ctx, L315 ctx, L352 ctx, L567 ctx, L628 ctx, L542 ctx, L498 ctx, L543 ctx, L323 ctx, L426 ctx, L440 ctx, L652 ctx, t5928 ctx, t5937 ctx⟩

end SevenDirections.Checked.B74
