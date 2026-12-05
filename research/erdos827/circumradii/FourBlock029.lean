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

/-! Conditional deductions for the seven-point chord proof, block 30. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B29

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL113 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL27 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W161 m → False
  ct2324 : ∀ m : Model G, W7 m → W17 m → W25 m → W32 m → W46 m → W80 m → W123 m → W127 m → W138 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL55 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → W130 m → False
  cL301 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W82 m → W121 m → False
  cL183 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W100 m → W156 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  ct2403 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W46 m → W64 m → W120 m → W156 m → False

theorem t2325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.ct2324 m h7 h17 h25 h32 h46 h80 h123 h127 h138 h159)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL143 (r926 m) (Seeds.swap_last h138) (Seeds.swap_first h131) (Seeds.swap_first h0) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t2326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.six12 (r246 m) h159 h17 h25 (Seeds.swap_last h62) (Seeds.swap_last h80) h138 (Seeds.swap_last h0))
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL214 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_last h32) (Seeds.swap_first h64) h46 h138)
    (fun h65 => t2325 ctx m h0 h7 h17 h25 h32 h46 h65 h80 h123 h138 h159)

theorem t2327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h101 : W101 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h123 => t2326 ctx m h0 h7 h17 h25 h32 h46 h80 h123 h138 h159)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.six26 (r3248 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h97) (Seeds.swap_last h7) h17 (Seeds.swap_last h32))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => ctx.cL15 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h100 h46 (Seeds.swap_last h7))
    (fun h101 => t2327 ctx m h0 h7 h17 h25 h32 h46 h80 h101 h138 h159)

theorem t2329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h157 => ctx.cL130 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) h138 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t2328 ctx m h0 h7 h17 h25 h32 h46 h80 h138 h159)
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => ctx.cL20 (r248 m) h25 (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t2330 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => ctx.cL213 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h181)) h25 (Seeds.swap_first h123))
    (fun h182 => Seeds.six25 (r200 m) h17 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h7) (Seeds.swap_first h46) h80 h182)
    (fun h183 => ctx.cL34 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h183)) h25 (Seeds.swap_first h123))
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h157 => ctx.cL130 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) h138 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL286 (r2670 m) h131 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h159) (Seeds.swap_first h66) (Seeds.swap_first h46) (Seeds.swap_first h80))
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => t2330 ctx m h7 h17 h25 h46 h80 h123 h138 h161)

theorem t2332 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL8 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL15 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h100 h46 (Seeds.swap_last h7))
    (fun h101 => Seeds.five37 (r2294 m) (Seeds.swap_first h25) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t2333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1760 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h25))
    (fun h157 => ctx.cL130 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) h138 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit66 (r1231 m) (Seeds.swap_first h25) (Seeds.swap_first h80) (Seeds.swap_first h185) h159)
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => Seeds.six42 (r3128 m) (Seeds.swap_last h123) (Seeds.swap_last h161) (Seeds.swap_last h131) h0 (Seeds.swap_first h64) (Seeds.swap_first h33) (Seeds.swap_last h25))

theorem t2334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h67 : W67 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.six25 (r200 m) h17 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h7) (Seeds.swap_first h46) h80 h182)
    (fun h183 => ctx.cL11 (r518 m) h80 (Seeds.swap_last h67) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => t2333 ctx m h0 h7 h25 h33 h46 h64 h80 h123 h131 h138 h185)

theorem t2335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h67 : W67 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t2332 ctx m h7 h17 h25 h33 h46 h62 h80 h123)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => t2334 ctx m h0 h7 h17 h25 h33 h46 h64 h67 h80 h123 h131 h138)
    (fun h65 => ctx.cL143 (r926 m) (Seeds.swap_last h138) (Seeds.swap_first h131) (Seeds.swap_first h0) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t2336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t2331 ctx m h0 h7 h17 h25 h33 h46 h66 h80 h123 h131 h138)
    (fun h67 => t2335 ctx m h0 h7 h17 h25 h33 h46 h67 h80 h123 h131 h138)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.five2 (r3756 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t2337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h80 : W80 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL21 (r24 m) (Seeds.swap_last h0) h25 h33 h7 h46 (Seeds.swap_last h122))
    (fun h123 => t2336 ctx m h0 h7 h17 h25 h33 h46 h80 h123 h131 h138)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t2337 ctx m h0 h7 h17 h25 h33 h46 h80 h131 h138)

theorem t2339 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t2329 ctx m h0 h7 h17 h25 h32 h46 h80 h138)
    (fun h33 => t2338 ctx m h0 h7 h17 h25 h33 h46 h80 h138)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.five0 (r1728 m) (Seeds.swap_last (Seeds.swap_first h7)) h17 (Seeds.swap_last (Seeds.swap_first h25)) h35)

theorem t2340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t2339 ctx m h0 h7 h17 h25 h46 h80 h138)

theorem L161 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  t2340 ctx m h0 h7 h25 h46 h80 h138

theorem t2341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h62 : W62 m) (h100 : W100 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => ctx.cL163 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h62) h100)
    (fun h34 => Seeds.five7 (r962 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_last h62) h100 h183)
    (fun h35 => ctx.cL15 (r2168 m) (Seeds.swap_first h25) h35 h47 h7)

theorem t2342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h62 : W62 m) (h81 : W81 m) (h100 : W100 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => t2341 ctx m h0 h7 h25 h47 h62 h100 h130 h183)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL36 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h185) (Seeds.swap_first h0) (Seeds.swap_first h62))

theorem t2343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h62 : W62 m) (h81 : W81 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => ctx.cL22 (r288 m) (Seeds.swap_last h25) (Seeds.swap_last h62) h98 (Seeds.swap_last h0) h47 (Seeds.swap_first h81))
    (fun h99 => ctx.cL210 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) h47 (Seeds.swap_first h99) (Seeds.swap_last h25))
    (fun h100 => t2342 ctx m h0 h7 h25 h47 h62 h81 h100 h130)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t2344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => ctx.cL165 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h0)) h81 (Seeds.swap_last h47))
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t2343 ctx m h0 h7 h25 h47 h62 h81 h130)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t2344 ctx m h0 h7 h25 h47 h65 h81)

theorem L55 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h81 : W81 m) (h130 : W130 m) : False :=
  t2345 ctx m h0 h7 h25 h47 h81 h130

theorem t2346 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h67 : W67 m) (h82 : W82 m) (h100 : W100 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit100 (r2992 m) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h67))
    (fun h140 => Seeds.unit60 (r657 m) h100 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h141 => ctx.cL247 (r488 m) h32 (Seeds.swap_last h42) (Seeds.swap_first h82) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.six7 (r1934 m) (Seeds.swap_first h121) (Seeds.swap_last h42) h0 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h66)) h63)
    (fun h67 => t2346 ctx m h0 h7 h26 h32 h42 h67 h82 h100 h121 h161)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit6 (r1764 m) (Seeds.swap_last h69) (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t2348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h82 : W82 m) (h100 : W100 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2347 ctx m h0 h7 h15 h26 h32 h42 h63 h82 h100 h121 h161)
    (fun h64 => ctx.cL281 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 h121 h32)
    (fun h65 => ctx.cL20 (r2528 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))

theorem t2349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h82 : W82 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL298 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h99) (Seeds.swap_first h82) h15)
    (fun h100 => t2348 ctx m h0 h7 h15 h26 h32 h42 h82 h100 h121 h161)
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t2350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h82 : W82 m) (h121 : W121 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL66 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h180) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => Seeds.five36 (r3296 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h16))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t2351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h82 : W82 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t2350 ctx m h0 h16 h26 h32 h82 h121 h139 h161)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL247 (r488 m) h32 (Seeds.swap_last h42) (Seeds.swap_first h82) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h82 : W82 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t2349 ctx m h0 h7 h15 h26 h32 h42 h82 h121 h161)
    (fun h16 => t2351 ctx m h0 h7 h16 h26 h32 h42 h82 h121 h161)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t2353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h82 : W82 m) (h121 : W121 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t2352 ctx m h0 h7 h26 h32 h42 h82 h121 h161)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL195 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h82 : W82 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t2353 ctx m h0 h7 h26 h32 h82 h121 h161)

theorem L301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h82 : W82 m) (h121 : W121 m) : False :=
  t2354 ctx m h0 h7 h26 h32 h82 h121

theorem t2355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h100 : W100 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL145 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h15) (Seeds.swap_last h26))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL87 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h120) (Seeds.swap_first h26))

theorem t2356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h100 : W100 m) (h120 : W120 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.cL24 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h156 h138 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t2355 ctx m h0 h7 h26 h32 h45 h100 h120 h140 h156)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t2357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h100 : W100 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r878 m) h120 (Seeds.swap_last h156) (Seeds.swap_last h180))
    (fun h181 => t2356 ctx m h0 h7 h26 h32 h45 h100 h120 h156 h181)
    (fun h182 => Seeds.five6 (r3008 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)) h32)
    (fun h183 => ctx.cL78 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h156 (Seeds.swap_last (Seeds.swap_first h183)) h32)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t2358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t2357 ctx m h0 h7 h26 h32 h45 h100 h120 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL43 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h156 (Seeds.swap_first h125) h32)

theorem t2359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit52 (r86 m) (Seeds.swap_last h42) h32 (Seeds.swap_first h100) (Seeds.swap_last h156))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => t2358 ctx m h0 h7 h26 h32 h45 h100 h156)
    (fun h46 => Seeds.unit6 (r1034 m) (Seeds.swap_last h156) h46 h100)
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem L183 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h100 : W100 m) (h156 : W156 m) : False :=
  t2359 ctx m h0 h7 h26 h32 h100 h156

theorem t2360 (ctx : Inputs G) (m : Model G) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit52 (r1044 m) (Seeds.swap_last h156) (Seeds.swap_last h34) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h157 => ctx.cL197 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last h157) (Seeds.swap_first h71) h26)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL15 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h44))
    (fun h160 => ctx.cL20 (r368 m) h26 (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t2361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit82 (r4813 m) h34 h15 (Seeds.swap_last h0) h71 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h7))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t2360 ctx m h15 h26 h34 h44 h71 h96 h129 h142)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t2362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r806 m) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h142) (Seeds.swap_last h120) h15 h34)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t2361 ctx m h0 h7 h15 h26 h34 h44 h71 h96 h120 h142)

theorem t2363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => L183 ctx (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) (Seeds.swap_last h7) h15 (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => ctx.cL12 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h140)) h7)
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t2362 ctx m h0 h7 h15 h26 h34 h44 h96 h120 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL12 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h140)) h7)
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => Seeds.six5 (r806 m) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h142) (Seeds.swap_last h120) h15 h34)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h66 : W66 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2364 ctx m h0 h7 h15 h34 h44 h66 h79 h120)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL160 (r722 m) (Seeds.swap_first h0) h15 h44 h81 h100)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.five21 (r4094 m) (Seeds.swap_first h83) (Seeds.swap_last h66) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t2366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h67 : W67 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL113 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h139 h67 h44)
    (fun h140 => ctx.cL12 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h140)) h7)
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => Seeds.five36 (r4158 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => t2365 ctx m h0 h7 h15 h26 h34 h44 h66 h100 h120)
    (fun h67 => t2366 ctx m h0 h7 h15 h34 h44 h67 h100 h120)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t2368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => t2363 ctx m h0 h7 h15 h26 h34 h44 h96 h120)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL66 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h7 (Seeds.swap_last h0))
    (fun h100 => t2367 ctx m h0 h7 h15 h26 h34 h44 h100 h120)
    (fun h101 => ctx.cL20 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 h34)

theorem t2369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t2368 ctx m h0 h7 h15 h26 h34 h44 h120)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h120 : W120 m) : False :=
  t2369 ctx m h0 h7 h26 h34 h44 h120

theorem t2370 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h181 => Seeds.unit92 (r1402 m) h156 h101 (Seeds.swap_last (Seeds.swap_first h181)) h31 (Seeds.swap_first h44) (Seeds.swap_last h120))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.six42 (r852 m) h142 (Seeds.swap_last h156) (Seeds.swap_first h184) h79 h15 (Seeds.swap_first h101) h44)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h131 : W131 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t2370 ctx m h7 h15 h31 h44 h79 h101 h120 h142 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL15 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h7))

theorem t2372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h129 => Seeds.five0 (r180 m) (Seeds.swap_last h44) (Seeds.swap_last h31) (Seeds.swap_last h142) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t2371 ctx m h0 h7 h15 h26 h31 h44 h79 h101 h131 h142 h156)

theorem t2373 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h129 => Seeds.six26 (r2960 m) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h129) (Seeds.swap_first h35))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2372 ctx m h0 h7 h15 h26 h31 h44 h79 h101 h142 h156)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => t2373 ctx m h7 h15 h26 h35 h44 h79 h101 h142 h156)

theorem t2375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t2374 ctx m h0 h7 h15 h26 h44 h79 h101 h142 h156)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h67 => ctx.cL21 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 h67 h44)
    (fun h68 => Seeds.six43 (r852 m) h120 h44 h26 (Seeds.swap_first h0) h142 h68 (Seeds.swap_first h101))
    (fun h69 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL70 (r24 m) (Seeds.swap_last h0) h26 h44 h71 h156)

theorem t2377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => t2376 ctx m h0 h7 h15 h26 h44 h81 h101 h120 h142 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t2378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h128 : W128 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.six54 (r252 m) (Seeds.swap_last h128) (Seeds.swap_last h0) h44 h15 h184 h120 (Seeds.swap_first h101) (Seeds.swap_last h26) h31)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL163 (r912 m) (Seeds.swap_last h15) h128 h125 (Seeds.swap_last h81) (Seeds.swap_first h184))

theorem t2379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => t2378 ctx m h0 h7 h15 h26 h31 h44 h81 h101 h128 h156 h184)
    (fun h129 => Seeds.five0 (r180 m) (Seeds.swap_last h44) (Seeds.swap_last h31) (Seeds.swap_last h142) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t2380 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => t2377 ctx m h0 h7 h15 h26 h44 h81 h101 h142 h156 h183)
    (fun h184 => t2379 ctx m h0 h7 h15 h26 h31 h44 h81 h101 h142 h156 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h81 : W81 m) (h101 : W101 m) (h128 : W128 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit92 (r601 m) h26 (Seeds.swap_last h156) h120 (Seeds.swap_first h101) h35 h7)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five13 (r3128 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h142) (Seeds.swap_first h156) (Seeds.swap_first h128))

theorem t2382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => t2381 ctx m h0 h7 h26 h35 h81 h101 h128 h142 h156)
    (fun h129 => Seeds.six26 (r2960 m) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h129) (Seeds.swap_first h35))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2383 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2380 ctx m h0 h7 h15 h26 h31 h44 h81 h101 h142 h156)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => t2382 ctx m h0 h7 h15 h26 h35 h44 h81 h101 h142 h156)

theorem t2384 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t2383 ctx m h0 h7 h15 h26 h44 h81 h101 h142 h156)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2385 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2375 ctx m h0 h7 h15 h26 h44 h79 h101 h156)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t2384 ctx m h0 h7 h15 h26 h44 h81 h101 h156)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2386 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.five6 (r3732 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h156) (Seeds.swap_last h180) h7)
    (fun h181 => Seeds.unit92 (r1402 m) h156 h101 (Seeds.swap_last (Seeds.swap_first h181)) h31 (Seeds.swap_first h44) (Seeds.swap_last h120))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => L161 ctx (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h44) (Seeds.swap_last h156) (Seeds.swap_first h184) (Seeds.swap_last h120))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2387 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2386 ctx m h7 h16 h31 h44 h79 h101 h120 h142 h156)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => Seeds.unit92 (r601 m) h26 (Seeds.swap_last h156) h120 (Seeds.swap_first h101) h35 h7)

theorem t2388 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t2387 ctx m h0 h7 h16 h26 h44 h79 h101 h120 h142 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL27 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_first h142) (Seeds.swap_last h156) (Seeds.swap_first h101) (Seeds.swap_first h125))

theorem t2389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h79 : W79 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t2388 ctx m h0 h7 h16 h26 h44 h79 h101 h142 h156)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2390 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h66 : W66 m) (h81 : W81 m) (h131 : W131 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five6 (r1802 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h44))

theorem t2391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h66 : W66 m) (h81 : W81 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t2390 ctx m h0 h7 h26 h44 h66 h81 h131 h156)

theorem t2392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t2391 ctx m h0 h7 h16 h26 h31 h44 h66 h81 h156)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL70 (r24 m) (Seeds.swap_last h0) h26 h44 h71 h156)

theorem t2393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL45 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => ctx.cL22 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h142) h67 h0)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h67 : W67 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2393 ctx m h0 h7 h16 h35 h44 h63 h67 h81 h126)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL24 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last h44) h67)

theorem t2395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t2394 ctx m h0 h7 h16 h26 h35 h44 h67 h81 h126)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL70 (r24 m) (Seeds.swap_last h0) h26 h44 h71 h156)

theorem t2396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => t2395 ctx m h0 h7 h16 h26 h35 h44 h81 h101 h126 h156)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h81 : W81 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2392 ctx m h0 h7 h16 h26 h31 h44 h81 h101 h156)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => t2396 ctx m h0 h7 h16 h26 h35 h44 h81 h101 h156)

theorem t2398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2389 ctx m h0 h7 h16 h26 h44 h79 h101 h156)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t2397 ctx m h0 h7 h16 h26 h44 h81 h101 h156)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t2385 ctx m h0 h7 h15 h26 h44 h101 h156)
    (fun h16 => t2398 ctx m h0 h7 h16 h26 h44 h101 h156)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h101 : W101 m) (h156 : W156 m) : False :=
  t2399 ctx m h0 h7 h26 h44 h101 h156

theorem t2400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h99 : W99 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL130 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h0))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.six6 (r36 m) h99 h141 h7 h26 h46 (Seeds.swap_last h156) (Seeds.swap_first h83))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t2401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h83 : W83 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r1274 m) (Seeds.swap_last h46) (Seeds.swap_last h156) (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL143 (r1046 m) (Seeds.swap_last h156) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h99 => t2400 ctx m h0 h7 h14 h26 h46 h64 h83 h99 h120 h156)
    (fun h100 => Seeds.unit6 (r1034 m) (Seeds.swap_last h156) h46 h100)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t2402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h46 : W46 m) (h64 : W64 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five36 (r552 m) (Seeds.swap_last h79) (Seeds.swap_last h31) (Seeds.swap_first h64) (Seeds.swap_last h156) (Seeds.swap_last h120))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t2401 ctx m h0 h7 h14 h26 h46 h64 h83 h120 h130 h156)

theorem t2403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h46 : W46 m) (h64 : W64 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t2402 ctx m h0 h7 h14 h26 h31 h46 h64 h120 h130 h156)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L161 ctx, L55 ctx, L301 ctx, L183 ctx, L251 ctx, L309 ctx, t2403 ctx⟩

end SevenDirections.Checked.B29
