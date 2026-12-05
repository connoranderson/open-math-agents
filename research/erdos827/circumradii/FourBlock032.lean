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
import FourLabels42

/-! Conditional deductions for the seven-point chord proof, block 33. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B32

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  ct2563 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W64 m → W120 m → W127 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL287 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W159 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL202 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W81 m → W120 m → False
  ct2637 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W99 m → W182 m → False
  ct2638 : ∀ m : Model G, W7 m → W17 m → W26 m → W31 m → W99 m → W121 m → W128 m → W160 m → W182 m → False
  ct2639 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W63 m → W68 m → W99 m → W121 m → W128 m → W160 m → W182 m → False

theorem t2564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit80 (r2587 m) (Seeds.swap_last h70) (Seeds.swap_last h0) (Seeds.swap_first h79) h35 (Seeds.swap_first h120) (Seeds.swap_last h159))
    (fun h80 => ctx.cL117 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) h159 h120 (Seeds.swap_last h26) (Seeds.swap_first h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit6 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))

theorem t2565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.six39 (r3734 m) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h69)) h7 (Seeds.swap_first h64) h26 (Seeds.swap_last h127))
    (fun h70 => t2564 ctx m h0 h7 h26 h35 h64 h70 h120 h127 h159)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t2566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.ct2563 m h0 h7 h26 h34 h64 h120 h127 h159)
    (fun h35 => t2565 ctx m h0 h7 h26 h35 h64 h120 h127 h159)

theorem t2567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t2566 ctx m h0 h7 h26 h64 h120 h127 h159)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem L287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h127 : W127 m) (h159 : W159 m) : False :=
  t2567 ctx m h0 h7 h26 h64 h127 h159

theorem t2568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h66 : W66 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL143 (r974 m) h33 h26 h120 h66 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h121 => Seeds.unit111 (r1395 m) (Seeds.swap_last h121) (Seeds.swap_first h129) (Seeds.swap_last h185) h16 (Seeds.swap_first h26) h66)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2569 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h80 : W80 m) (h100 : W100 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.five40 (r2694 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h185)) h100 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six16 (r1616 m) h141 (Seeds.swap_last h16) (Seeds.swap_first h0) h129 (Seeds.swap_first h80) (Seeds.swap_first h67) (Seeds.swap_first h26))
    (fun h142 => Seeds.six39 (r3434 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h80 : W80 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.six39 (r4136 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => t2569 ctx m h0 h16 h26 h33 h67 h80 h100 h120 h129 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2571 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit80 (r3619 m) (Seeds.swap_last h139) (Seeds.swap_last h129) h7 (Seeds.swap_first h185) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit72 (r3500 m) (Seeds.swap_last (Seeds.swap_first h82)) h0 (Seeds.swap_first h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.six39 (r3434 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t2571 ctx m h0 h7 h16 h26 h33 h67 h82 h98 h120 h129 h185)
    (fun h99 => Seeds.six39 (r4136 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cK55 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h80 => t2570 ctx m h0 h7 h16 h26 h33 h67 h80 h120 h129 h185)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t2572 ctx m h0 h7 h16 h26 h33 h64 h67 h82 h120 h129 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2574 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t2573 ctx m h0 h7 h16 h26 h33 h64 h67 h120 h129 h185)
    (fun h121 => ctx.cL143 (r128 m) h7 h16 h67 h121 h185)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2575 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2568 ctx m h0 h7 h16 h26 h33 h64 h66 h129 h185)
    (fun h67 => t2574 ctx m h0 h7 h16 h26 h33 h64 h67 h129 h185)
    (fun h68 => ctx.cL20 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) h185 h68)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit6 (r3410 m) h185 (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h66 : W66 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL143 (r974 m) h33 h26 h120 h66 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h121 => Seeds.six49 (r3078 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h33) (Seeds.swap_first h26) h185 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2577 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.six40 (r3422 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) h185 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h121 => ctx.cL143 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2578 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.six82 (r1812 m) (Seeds.swap_last (Seeds.swap_first h157)) h33 (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) h185 h96)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t2577 ctx m h0 h7 h26 h46 h64 h79 h96 h129 h159 h185)
    (fun h160 => Seeds.unit100 (r1198 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h185))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2579 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r3583 m) (Seeds.swap_first h42) (Seeds.swap_first h71) (Seeds.swap_last h33) (Seeds.swap_last h185) (Seeds.swap_first h26))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL235 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h44 h64)
    (fun h45 => Seeds.unit52 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h96 h33)
    (fun h46 => t2578 ctx m h0 h7 h26 h33 h46 h64 h71 h79 h96 h129 h185)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t2579 ctx m h0 h7 h17 h26 h33 h64 h71 h79 h96 h129 h185)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five13 (r1712 m) h129 (Seeds.swap_last h64) (Seeds.swap_last h71) (Seeds.swap_first h79) (Seeds.swap_first h98))
    (fun h99 => Seeds.unit82 (r4463 m) (Seeds.swap_first h99) (Seeds.swap_first h64) (Seeds.swap_last h79) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h185)) h7)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2581 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h79 : W79 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2576 ctx m h0 h7 h17 h26 h33 h64 h66 h185)
    (fun h67 => ctx.cL20 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => ctx.cL20 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) h185 h68)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit6 (r3410 m) h185 (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h71 => t2580 ctx m h0 h7 h17 h26 h33 h64 h71 h79 h129 h185)

theorem t2582 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h80 : W80 m) (h99 : W99 m) (h121 : W121 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit107 (r1394 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17))
    (fun h158 => Seeds.six55 (r1284 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h121) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h158) h7 (Seeds.swap_first h26))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL270 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2583 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h80 : W80 m) (h99 : W99 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t2582 ctx m h0 h7 h17 h26 h33 h64 h80 h99 h121 h138 h185)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h80 : W80 m) (h99 : W99 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t2583 ctx m h0 h7 h17 h26 h33 h64 h80 h99 h138 h185)
    (fun h139 => Seeds.unit111 (r688 m) (Seeds.swap_last h80) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h0) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h129 : W129 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit107 (r1394 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17))
    (fun h158 => ctx.cL191 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h129) (Seeds.swap_first h0))
    (fun h159 => Seeds.six49 (r1616 m) (Seeds.swap_last h100) (Seeds.swap_first h42) (Seeds.swap_last h17) (Seeds.swap_last h64) (Seeds.swap_first h159) (Seeds.swap_first h0))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2586 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => t2585 ctx m h0 h17 h33 h42 h64 h80 h100 h129 h141 h185)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2587 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t2586 ctx m h0 h7 h17 h33 h42 h64 h80 h100 h129 h185)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL235 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h44 h64)
    (fun h45 => ctx.cL14 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h46 => ctx.cL74 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2588 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h80 : W80 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r769 m) h129 h96 (Seeds.swap_last h80) (Seeds.swap_last h17))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t2584 ctx m h0 h7 h17 h26 h33 h64 h80 h99 h129 h185)
    (fun h100 => t2587 ctx m h0 h7 h17 h26 h33 h64 h80 h100 h129 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2589 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2581 ctx m h0 h7 h17 h26 h33 h64 h79 h129 h185)
    (fun h80 => t2588 ctx m h0 h7 h17 h26 h33 h64 h80 h129 h185)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2590 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h64 : W64 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h15 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h16 => t2575 ctx m h0 h7 h16 h26 h33 h64 h129 h185)
    (fun h17 => t2589 ctx m h0 h7 h17 h26 h33 h64 h129 h185)

theorem t2591 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h64 : W64 m) (h66 : W66 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six64 m h7 h15 h79 h64 h66 h0)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2367 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t2591 ctx m h0 h7 h15 h44 h64 h66 h185)
    (fun h45 => Seeds.unit60 (r2827 m) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.unit83 (r626 m) h46 h121 h0 h66 (Seeds.swap_first h15) h35)
    (fun h47 => ctx.cL14 (r24 m) (Seeds.swap_last h0) h26 h35 h47)

theorem t2593 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h121 : W121 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h15 => t2592 ctx m h0 h7 h15 h26 h35 h64 h66 h121 h185)
    (fun h16 => Seeds.unit111 (r1395 m) (Seeds.swap_last h121) (Seeds.swap_first h129) (Seeds.swap_last h185) h16 (Seeds.swap_first h26) h66)
    (fun h17 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)

theorem t2594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h66 : W66 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)
    (fun h121 => t2593 ctx m h0 h7 h26 h35 h64 h66 h121 h129 h185)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL281 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h98) (Seeds.swap_last h26) (Seeds.swap_first h82))
    (fun h157 => Seeds.six28 (r1142 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h64)) h157 (Seeds.swap_first h129))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five37 (r2330 m) h159 (Seeds.swap_first h129) h98 (Seeds.swap_last h185) h7)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2596 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h67 : W67 m) (h98 : W98 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL5 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_first h79) h185 h67 h35)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t2595 ctx m h0 h7 h26 h35 h64 h82 h98 h129 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2597 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h99 : W99 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h140 => ctx.cL47 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h140)) h35)
    (fun h141 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h67 : W67 m) (h99 : W99 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t2597 ctx m h0 h7 h26 h35 h42 h64 h99 h129 h185)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL24 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last h67))
    (fun h45 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h46 => ctx.cL165 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h46) (Seeds.swap_last h67) (Seeds.swap_first h129))
    (fun h47 => ctx.cL14 (r24 m) (Seeds.swap_last h0) h26 h35 h47)

theorem t2599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h67 : W67 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t2596 ctx m h0 h7 h26 h35 h64 h67 h98 h129 h185)
    (fun h99 => t2598 ctx m h0 h7 h26 h35 h64 h67 h99 h129 h185)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2600 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2594 ctx m h0 h7 h26 h35 h64 h66 h129 h185)
    (fun h67 => t2599 ctx m h0 h7 h26 h35 h64 h67 h129 h185)
    (fun h68 => ctx.cL20 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) h185 h68)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit6 (r3410 m) h185 (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t2601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => t2590 ctx m h0 h7 h26 h33 h64 h129 h185)
    (fun h34 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))
    (fun h35 => t2600 ctx m h0 h7 h26 h35 h64 h129 h185)

theorem L147 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h129 : W129 m) (h185 : W185 m) : False :=
  t2601 ctx m h0 h7 h26 h64 h129 h185

theorem t2602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => ctx.cL258 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL47 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h157 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t2603 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => ctx.cL300 (r62 m) h42 h26 h7 h34 (Seeds.swap_last h157) (Seeds.swap_last h127))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL251 m h0 h7 h26 h34 h44 h120)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t2602 ctx m h0 h7 h26 h34 h47 h65 h127 h157)

theorem t2604 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit72 (r2786 m) (Seeds.swap_last h26) h138 h7 (Seeds.swap_first h127) h65)
    (fun h139 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.five24 (r2234 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h184) h120 h7 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.five7 (r4136 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h26))
    (fun h143 => Seeds.six6 (r2402 m) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h143)) h184 (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_first h7) h157)

theorem t2605 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2604 ctx m h0 h7 h26 h65 h79 h96 h120 h127 h157 h184)
    (fun h80 => ctx.cL165 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) h157 (Seeds.swap_last (Seeds.swap_first h80)) h7)
    (fun h81 => ctx.cL117 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_last h81))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit66 (r987 m) h44 h184 (Seeds.swap_last h65) h26)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => t2605 ctx m h0 h7 h26 h35 h46 h65 h96 h120 h127 h157 h184)
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2607 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL11 (r1040 m) (Seeds.swap_last h127) h157 (Seeds.swap_first h26) h181)
    (fun h182 => ctx.cL8 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2606 ctx m h0 h7 h26 h35 h65 h96 h120 h127 h157 h184)
    (fun h185 => ctx.cL258 (r998 m) h127 h120 h157 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t2608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six70 (r1166 m) (Seeds.swap_first h42) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h127))
    (fun h80 => ctx.cK55 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h66) (Seeds.swap_first h65))
    (fun h81 => ctx.cL117 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_last h81))
    (fun h82 => Seeds.five36 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2609 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t2608 ctx m h0 h7 h26 h35 h42 h65 h66 h101 h120 h127 h157 h184)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit66 (r987 m) h44 h184 (Seeds.swap_last h65) h26)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit111 (r622 m) h26 (Seeds.swap_first h65) (Seeds.swap_last h120) (Seeds.swap_last h66) h46 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.six6 (r3602 m) (Seeds.swap_last h127) (Seeds.swap_first h65) (Seeds.swap_first h101) (Seeds.swap_first h35) (Seeds.swap_last h66) h0 (Seeds.swap_last h180))
    (fun h181 => ctx.cL11 (r1040 m) (Seeds.swap_last h127) h157 (Seeds.swap_first h26) h181)
    (fun h182 => ctx.cL8 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2609 ctx m h0 h7 h26 h35 h65 h66 h101 h120 h127 h157 h184)
    (fun h185 => ctx.cL258 (r998 m) h127 h120 h157 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t2611 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h69 : W69 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL11 (r1040 m) (Seeds.swap_last h127) h157 (Seeds.swap_first h26) h181)
    (fun h182 => ctx.cL8 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL296 (r2474 m) (Seeds.swap_last (Seeds.swap_first h69)) h184 (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => ctx.cL258 (r998 m) h127 h120 h157 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t2612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h101 : W101 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => t2610 ctx m h0 h7 h26 h35 h65 h66 h101 h120 h127 h157)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2611 ctx m h7 h26 h65 h69 h101 h120 h127 h157)
    (fun h70 => ctx.cL20 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t2613 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => t2607 ctx m h0 h7 h26 h35 h65 h96 h120 h127 h157)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t2612 ctx m h0 h7 h26 h35 h65 h101 h120 h127 h157)

theorem t2614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => ctx.cL14 (r1040 m) (Seeds.swap_last h127) h157 (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t2603 ctx m h0 h7 h26 h34 h65 h120 h127 h157)
    (fun h35 => t2613 ctx m h0 h7 h26 h35 h65 h120 h127 h157)

theorem t2615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => t2614 ctx m h0 h7 h26 h65 h120 h127 h157)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L216 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h127 : W127 m) (h157 : W157 m) : False :=
  t2615 ctx m h0 h7 h26 h65 h127 h157

theorem t2616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)
    (fun h16 => Seeds.unit107 (r1431 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t2617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.six6 (r1956 m) h121 (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h129) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.six45 (r1950 m) h121 (Seeds.swap_first h185) (Seeds.swap_last h33) (Seeds.swap_last h65) (Seeds.swap_first h7) (Seeds.swap_last h69) (Seeds.swap_first h158) (Seeds.swap_first h0))
    (fun h70 => ctx.cL143 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h70 h47 h33)
    (fun h71 => Seeds.unit6 (r3434 m) (Seeds.swap_last h185) (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t2618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => t2617 ctx m h0 h7 h33 h47 h65 h96 h121 h129 h158 h185)
    (fun h130 => Seeds.unit107 (r2137 m) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h7) h130 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t2619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2618 ctx m h0 h7 h14 h33 h47 h65 h96 h121 h158 h185)
    (fun h15 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)
    (fun h16 => Seeds.unit107 (r1431 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL14 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t2616 ctx m h0 h7 h26 h44 h65 h96 h121 h185)
    (fun h45 => ctx.cL20 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t2619 ctx m h0 h7 h26 h33 h47 h65 h96 h121 h158 h185)

theorem t2621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => ctx.cL197 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h158 (Seeds.swap_last h65) h142)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.five13 (r3026 m) (Seeds.swap_first h139) (Seeds.swap_first h26) (Seeds.swap_last h158) h96 (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.six6 (r1638 m) (Seeds.swap_first h185) h26 (Seeds.swap_first h7) h141 h121 h158 (Seeds.swap_last h65))
    (fun h142 => t2621 ctx m h0 h7 h35 h65 h121 h142 h158)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h96 : W96 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h33 => t2620 ctx m h0 h7 h26 h33 h65 h96 h121 h158 h185)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t2622 ctx m h0 h7 h26 h35 h65 h96 h121 h158 h185)

theorem t2624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h131 : W131 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)
    (fun h16 => Seeds.six4 (r1106 m) (Seeds.swap_last h121) (Seeds.swap_first h0) h31 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h158) (Seeds.swap_last h16) (Seeds.swap_first h131))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t2625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => t2624 ctx m h0 h7 h31 h65 h100 h121 h131 h142 h158 h185)

theorem t2626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit100 (r478 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h31) (Seeds.swap_last h0) (Seeds.swap_last h185))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.six6 (r1638 m) (Seeds.swap_first h185) h26 (Seeds.swap_first h7) h141 h121 h158 (Seeds.swap_last h65))
    (fun h142 => t2625 ctx m h0 h7 h31 h65 h100 h121 h142 h158 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => ctx.cL197 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h158 (Seeds.swap_last h65) h142)
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => ctx.cL121 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 h131 h65)

theorem t2628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)
    (fun h16 => t2627 ctx m h0 h7 h16 h26 h33 h65 h121 h142 h158)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t2629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.six6 (r1638 m) (Seeds.swap_first h185) h26 (Seeds.swap_first h7) h141 h121 h158 (Seeds.swap_last h65))
    (fun h142 => t2628 ctx m h0 h7 h26 h33 h65 h121 h142 h158 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h100 : W100 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2626 ctx m h0 h7 h26 h31 h65 h100 h121 h158 h185)
    (fun h32 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h33 => t2629 ctx m h0 h7 h26 h33 h65 h100 h121 h158 h185)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h121 : W121 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t2623 ctx m h0 h7 h26 h65 h96 h121 h158 h185)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t2630 ctx m h0 h7 h26 h65 h100 h121 h158 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => t2631 ctx m h0 h7 h26 h65 h121 h158 h185)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h158 : W158 m) (h185 : W185 m) : False :=
  t2632 ctx m h0 h7 h26 h65 h158 h185

theorem L202 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h66 : W66 m) (h81 : W81 m) (h120 : W120 m) : False :=
  Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26

theorem t2633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL44 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h68) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h82 => ctx.cL66 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h99) h0 (Seeds.swap_last h7))
    (fun h83 => Seeds.unit107 (r654 m) (Seeds.swap_last h125) h182 h7 h31 h83)

theorem t2634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2633 ctx m h0 h7 h15 h31 h68 h99 h125 h139 h182)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => ctx.cL163 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h125)) h33 h26)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.five37 (r206 m) h68 h0 (Seeds.swap_first h99) (Seeds.swap_first h35) (Seeds.swap_first h139))

theorem t2635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h125 : W125 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => ctx.cL20 (r3752 m) (Seeds.swap_first h128) (Seeds.swap_first h143) h125)
    (fun h129 => ctx.cL305 (r1982 m) h182 (Seeds.swap_last h129) (Seeds.swap_first h68) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h0))
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t2634 ctx m h0 h7 h15 h26 h68 h99 h125 h139 h182)
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => t2635 ctx m h0 h15 h26 h68 h125 h143 h182)

theorem t2637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.five0 (r1280 m) (Seeds.swap_last h120) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68))
    (fun h121 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t2636 ctx m h0 h7 h15 h26 h68 h99 h125 h182)

theorem t2638 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.five13 (r1224 m) h128 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h160) h26 (Seeds.swap_last h99))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cK54 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_first h45) (Seeds.swap_last h160) h31)
    (fun h46 => Seeds.unit73 (r3845 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h46) (Seeds.swap_first h7) h121 h26)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2638 ctx m h7 h17 h26 h31 h99 h121 h128 h160 h182)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L287 ctx, L147 ctx, L216 ctx, L265 ctx, L202 ctx, t2637 ctx, t2638 ctx, t2639 ctx⟩

end SevenDirections.Checked.B32
