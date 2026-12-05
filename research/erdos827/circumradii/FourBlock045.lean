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
import FourLabels33
import FourLabels34
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 46. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B45

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  ct3565 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W42 m → W63 m → W120 m → False
  ct3572 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W45 m → W63 m → W120 m → False
  ct3580 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W47 m → W63 m → W120 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL170 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W71 m → W126 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL81 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W45 m → W67 m → W130 m → False
  cL257 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W125 m → W141 m → False
  cL83 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W130 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL53 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W130 m → W140 m → False

theorem t3581 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.ct3565 m h0 h7 h14 h26 h34 h42 h63 h120)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.ct3572 m h0 h7 h14 h26 h34 h45 h63 h120)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.ct3580 m h0 h7 h14 h26 h34 h47 h63 h120)

theorem L51 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) : False :=
  t3581 ctx m h0 h7 h14 h26 h34 h63 h120

theorem t3582 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL297 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h81) (Seeds.swap_last h139) h0 h63)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL14 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last h83) (Seeds.swap_last h71))

theorem t3583 (_ctx : Inputs G) (m : Model G) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit6 (r1832 m) h141 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit52 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) h126 (Seeds.swap_first h141))
    (fun h160 => Seeds.five21 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h160) h141 (Seeds.swap_last h14))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t3582 ctx m h0 h7 h14 h34 h63 h71 h139)
    (fun h140 => Seeds.unit60 (r663 m) h71 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => t3583 ctx m h14 h26 h34 h63 h121 h126 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h71 : W71 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t3584 ctx m h0 h7 h14 h26 h34 h63 h71 h121 h126)
    (fun h64 => ctx.cL298 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h71 h34)
    (fun h65 => ctx.cL211 (r126 m) h7 h0 (Seeds.swap_first h65) h71 h34 h121)

theorem t3586 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t3585 ctx m h0 h7 h14 h26 h34 h71 h121 h126)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL82 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_last h126) h7 h125)

theorem L170 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) : False :=
  t3586 ctx m h0 h7 h14 h26 h34 h71 h126

theorem t3587 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h183 => ctx.cL20 (r200 m) (Seeds.swap_last h66) h79 h183)
    (fun h184 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)

theorem t3588 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t3587 ctx m h26 h35 h63 h66 h79 h120 h140)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3589 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h120 : W120 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.six5 (r1760 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h7) (Seeds.swap_first h66) h182)
    (fun h183 => Seeds.unit6 (r1016 m) h156 h139 h183)
    (fun h184 => Seeds.six49 (r552 m) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h66) h26 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h35))
    (fun h185 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)

theorem t3590 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h120 : W120 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t3589 ctx m h7 h14 h26 h35 h63 h66 h96 h120 h139 h156)
    (fun h140 => Seeds.six26 (r3726 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h96) (Seeds.swap_first h63) h7)
    (fun h141 => Seeds.six1 (r300 m) (Seeds.swap_last (Seeds.swap_first h141)) h120 (Seeds.swap_last h26) h66 h42 (Seeds.swap_last h7))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3591 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t3590 ctx m h7 h14 h26 h35 h42 h63 h66 h96 h120 h156)
    (fun h157 => ctx.cL11 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_first h42) h7 (Seeds.swap_first h96))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL70 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h130)) h83)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL243 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h139) (Seeds.swap_last h96) h63)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL286 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h0) (Seeds.swap_last h120))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3593 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t3591 ctx m h7 h14 h26 h35 h42 h63 h66 h83 h96 h120 h130)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL243 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h96 (Seeds.swap_last h120) (Seeds.swap_first h130))
    (fun h46 => t3592 ctx m h0 h7 h14 h35 h46 h63 h96 h120)
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t3594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL158 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last h0) h14 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six52 (r2666 m) (Seeds.swap_first h14) h66 (Seeds.swap_first h63) h7 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h130 => t3593 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h96 h120 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3595 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit61 (r618 m) (Seeds.swap_first h83) (Seeds.swap_last h66) h98 (Seeds.swap_last h183) h129)
    (fun h184 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)

theorem t3596 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL243 (r896 m) (Seeds.swap_last h120) h139 h129 (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h140 => t3595 ctx m h7 h26 h35 h63 h66 h83 h98 h120 h129 h140)
    (fun h141 => Seeds.unit100 (r3826 m) (Seeds.swap_last h141) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h120))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3597 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL191 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) h130 (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h184 => Seeds.six52 (r4046 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h185 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)

theorem t3598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t3597 ctx m h7 h14 h26 h35 h63 h66 h98 h120 h130 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.unit100 (r3826 m) (Seeds.swap_last h141) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h120))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3596 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h98 h120 h129)
    (fun h130 => t3598 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h98 h120 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3600 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => ctx.cL216 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h99) (Seeds.swap_last h26) (Seeds.swap_first h14) (Seeds.swap_first h83))
    (fun h157 => Seeds.unit72 (r1398 m) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h63) h157 (Seeds.swap_first h0))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => Seeds.six62 (r1118 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h42) (Seeds.swap_last h83))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL14 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h35) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => t3600 ctx m h0 h7 h14 h26 h35 h46 h63 h83 h99)
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t3602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h83 : W83 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => t3594 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h96 h120)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t3599 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h98 h120)
    (fun h99 => t3601 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h99 h120)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3603 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3588 ctx m h0 h7 h14 h26 h35 h63 h66 h79 h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => t3602 ctx m h0 h7 h14 h26 h35 h63 h66 h83 h120)

theorem t3604 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.six24 (r542 m) h98 (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h35) (Seeds.swap_first h120) (Seeds.swap_first h63) (Seeds.swap_last h67))
    (fun h157 => ctx.cL111 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h157 (Seeds.swap_first h26))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL294 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h159) (Seeds.swap_first h120))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3605 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t3604 ctx m h0 h7 h14 h26 h35 h63 h67 h98 h120 h129)
    (fun h99 => Seeds.six39 (r4136 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)

theorem t3606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3605 ctx m h0 h7 h14 h26 h35 h63 h67 h120 h129)
    (fun h130 => Seeds.unit61 (r684 m) h35 (Seeds.swap_last h0) h67 (Seeds.swap_last h130) (Seeds.swap_last h120))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3607 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit66 (r61 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h156 (Seeds.swap_first h35))
    (fun h157 => ctx.cL111 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h157 (Seeds.swap_first h26))
    (fun h158 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL297 (r24 m) (Seeds.swap_last h0) h26 h35 h70 h120 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL165 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h7) (Seeds.swap_last h26))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3607 ctx m h0 h7 h14 h26 h35 h70 h120 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3609 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => t3603 ctx m h0 h7 h14 h26 h35 h63 h66 h120)
    (fun h67 => t3606 ctx m h0 h7 h14 h26 h35 h63 h67 h120)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t3608 ctx m h0 h7 h14 h26 h35 h70 h120)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L50 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h120 : W120 m) : False :=
  t3609 ctx m h0 h7 h14 h26 h35 h63 h120

theorem t3610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL152 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h45 h98)
    (fun h99 => ctx.cL60 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h67) h14 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h100 => ctx.cL3 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL6 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t3611 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h67 : W67 m) (h81 : W81 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL45 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h81 h45)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL78 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h14) h130 (Seeds.swap_first h45))

theorem t3612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h130 : W130 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL24 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h156 h138 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL278 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h181) (Seeds.swap_last h63) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit111 (r657 m) (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_last h160) (Seeds.swap_last h14) (Seeds.swap_first h63) (Seeds.swap_first h138))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3613 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => t3612 ctx m h0 h14 h26 h34 h45 h63 h130 h138 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.five2 (r3672 m) (Seeds.swap_first h83) (Seeds.swap_first h14) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL243 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) (Seeds.swap_first h0) (Seeds.swap_first h26))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit61 (r2791 m) (Seeds.swap_last h64) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h83)) h14)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.five2 (r3672 m) (Seeds.swap_first h83) (Seeds.swap_first h14) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL243 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) (Seeds.swap_first h0) (Seeds.swap_first h26))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t3613 ctx m h0 h14 h26 h34 h45 h63 h67 h83 h130 h138)
    (fun h64 => t3614 ctx m h0 h14 h26 h64 h67 h83 h130 h138)
    (fun h65 => Seeds.five18 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_last h67) (Seeds.swap_first h83) h65)

theorem t3616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => t3615 ctx m h0 h7 h14 h26 h34 h45 h67 h83 h130 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL68 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h67))
    (fun h141 => ctx.cL225 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h141) (Seeds.swap_last h67) (Seeds.swap_first h83))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit72 (r2154 m) (Seeds.swap_first h79) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h45)) h130 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3611 ctx m h0 h7 h14 h26 h45 h67 h81 h130)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3616 ctx m h0 h7 h14 h26 h34 h45 h67 h83 h130)

theorem t3618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h63 : W63 m) (h98 : W98 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL24 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h156 h138 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six19 (r156 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h141) (Seeds.swap_last h14) h98 h63 h45)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h130 : W130 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1379 m) h159 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL45 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h81 h45)
    (fun h82 => Seeds.unit52 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h98 h82)
    (fun h83 => Seeds.six35 (r1766 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h67) (Seeds.swap_last h159) (Seeds.swap_first h98) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t3618 ctx m h0 h7 h14 h26 h45 h63 h98 h130 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.five13 (r272 m) h67 (Seeds.swap_last h26) h35 (Seeds.swap_first h45) (Seeds.swap_first h158))
    (fun h159 => t3619 ctx m h0 h7 h14 h45 h63 h67 h98 h130 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL78 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h14) h130 (Seeds.swap_first h45))
    (fun h82 => Seeds.unit73 (r2704 m) h35 (Seeds.swap_last h0) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h67 : W67 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t3620 ctx m h0 h7 h14 h26 h35 h45 h63 h67 h98 h130)
    (fun h64 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h65 => t3621 ctx m h0 h7 h14 h35 h45 h65 h67 h130)

theorem t3623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => ctx.cL86 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) h101 (Seeds.swap_first h180) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h181 => Seeds.unit72 (r2878 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h79)) h35 (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL278 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h101 (Seeds.swap_last (Seeds.swap_first h183)) h35)
    (fun h184 => Seeds.unit52 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h67))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3623 ctx m h0 h7 h14 h26 h35 h45 h63 h67 h79 h101 h130)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL45 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h81 h45)
    (fun h82 => ctx.cL14 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL78 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h14) h130 (Seeds.swap_first h45))
    (fun h82 => Seeds.unit73 (r2704 m) h35 (Seeds.swap_last h0) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h67 : W67 m) (h101 : W101 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t3624 ctx m h0 h7 h14 h26 h35 h45 h63 h67 h101 h130)
    (fun h64 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))
    (fun h65 => t3625 ctx m h0 h7 h14 h35 h45 h65 h67 h101 h130)

theorem t3627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t3622 ctx m h0 h7 h14 h26 h35 h45 h67 h98 h130)
    (fun h99 => ctx.cL60 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h67) h14 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t3626 ctx m h0 h7 h14 h26 h35 h45 h67 h101 h130)

theorem t3628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3610 ctx m h0 h7 h14 h26 h33 h45 h67 h130)
    (fun h34 => t3617 ctx m h0 h7 h14 h26 h34 h45 h67 h130)
    (fun h35 => t3627 ctx m h0 h7 h14 h26 h35 h45 h67 h130)

theorem L81 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) : False :=
  t3628 ctx m h0 h7 h14 h26 h45 h67 h130

theorem t3629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six25 (r1806 m) (Seeds.swap_first h79) h47 h141 (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL258 m h0 h7 h26 h47 h82 h125)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h47 : W47 m) (h125 : W125 m) (h141 : W141 m) : False :=
  t3629 ctx m h0 h7 h14 h26 h47 h125 h141

theorem t3630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h181 => Seeds.six53 (r126 m) h0 h27 h83 h67 h7 (Seeds.swap_last h98) h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit6 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.six25 (r2640 m) (Seeds.swap_first h98) (Seeds.swap_first h83) h184 (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h14))
    (fun h185 => ctx.cL36 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h185) (Seeds.swap_first h0) (Seeds.swap_first h62))

theorem t3631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => t3630 ctx m h0 h7 h14 h27 h62 h67 h83 h98 h130)
    (fun h99 => ctx.cL29 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h0))
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL20 (r968 m) h27 (Seeds.swap_last h34) (Seeds.swap_last h101))

theorem t3632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL87 m h0 h7 h14 h27 h67 h81)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3631 ctx m h0 h7 h14 h27 h34 h62 h67 h83 h130)

theorem t3633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL87 m h0 h7 h14 h27 h67 h81)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.five18 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_last h67) (Seeds.swap_first h83) h65)

theorem t3634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t3632 ctx m h0 h7 h14 h27 h34 h62 h67 h130)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL82 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last h67) h27 h64)
    (fun h65 => t3633 ctx m h0 h7 h14 h27 h34 h65 h67)

theorem L83 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h67 : W67 m) (h130 : W130 m) : False :=
  t3634 ctx m h0 h7 h14 h27 h34 h67 h130

theorem t3635 (ctx : Inputs G) (m : Model G) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h122 : W122 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cK63 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h96) (Seeds.swap_last h34) (Seeds.swap_first h43))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.six86 (r1488 m) (Seeds.swap_last h83) h27 (Seeds.swap_first h122) (Seeds.swap_first h159) h43 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3636 (_ctx : Inputs G) (m : Model G) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h66 : W66 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit6 (r398 m) h62 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.six52 (r156 m) h182 (Seeds.swap_first h83) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h161)) h66 h62 (Seeds.swap_last h14))
    (fun h183 => Seeds.six67 (r1134 m) (Seeds.swap_first h129) (Seeds.swap_last h122) (Seeds.swap_first h66) h161 (Seeds.swap_last h34) (Seeds.swap_first h183) (Seeds.swap_first h43))
    (fun h184 => Seeds.unit111 (r2812 m) h184 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h27) (Seeds.swap_first h66) (Seeds.swap_last h43))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => t3636 ctx m h14 h27 h34 h43 h62 h66 h83 h122 h129 h138 h161)
    (fun h67 => ctx.cL186 m h0 h7 h14 h43 h67 h129)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL20 (r2912 m) (Seeds.swap_first h62) h83 h71)

theorem t3638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL138 (r902 m) h138 h122 (Seeds.swap_first h7) h127 (Seeds.swap_last h27) (Seeds.swap_last h34))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3637 ctx m h0 h7 h14 h27 h34 h43 h62 h83 h122 h129 h138 h161)
    (fun h130 => Seeds.unit52 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) h122 (Seeds.swap_first h161))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t3635 ctx m h27 h34 h43 h83 h122 h159)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t3638 ctx m h0 h7 h14 h27 h34 h43 h62 h83 h122 h138 h161)

theorem t3640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t3639 ctx m h0 h7 h14 h27 h34 h43 h62 h83 h122 h138)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h65 => ctx.cL246 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h65) h138)

theorem t3641 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h83 : W83 m) (h98 : W98 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.five36 (r204 m) (Seeds.swap_last h14) h61 (Seeds.swap_first h34) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.six7 (r3080 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h43) (Seeds.swap_last h83) h161 (Seeds.swap_last (Seeds.swap_first h183)))

theorem t3642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h83 : W83 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL11 (r296 m) (Seeds.swap_last h61) h98 (Seeds.swap_first h34) h182)
    (fun h183 => t3641 ctx m h0 h14 h27 h34 h43 h61 h83 h98 h183)
    (fun h184 => ctx.cL214 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)) h184 (Seeds.swap_first h0) (Seeds.swap_last h34))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t3642 ctx m h0 h7 h14 h27 h34 h43 h61 h83 h98 h124 h138)
    (fun h99 => ctx.cL47 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h99) h124)
    (fun h100 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3643 ctx m h0 h7 h14 h27 h34 h43 h61 h83 h124 h138)
    (fun h62 => ctx.cK55 (r126 m) h7 h0 h62 h27 h124)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL70 (r2 m) h0 h14 h43 h64 (Seeds.swap_last h138))
    (fun h65 => ctx.cL246 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h65) h138)

theorem t3645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => t3640 ctx m h0 h7 h14 h27 h34 h43 h83 h122 h138)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t3644 ctx m h0 h7 h14 h27 h34 h43 h83 h124 h138)
    (fun h125 => ctx.cL93 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 (Seeds.swap_last h34) h7 (Seeds.swap_first h43) h138)

theorem t3646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL147 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h27) (Seeds.swap_first h158) (Seeds.swap_first h83) (Seeds.swap_last h138))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit92 (r604 m) h43 h158 (Seeds.swap_last h138) h99 (Seeds.swap_first h35) h7)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h125 : W125 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit107 (r640 m) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h43) (Seeds.swap_last h66) h27)
    (fun h67 => ctx.cL186 m h0 h7 h14 h43 h67 h129)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.five40 (r1958 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit61 (r2041 m) h122 h129 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h161) h35)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL20 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h125 => t3647 ctx m h0 h7 h14 h27 h35 h43 h125 h129 h138)

theorem t3649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit111 (r2812 m) h184 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h27) (Seeds.swap_first h66) (Seeds.swap_last h43))
    (fun h67 => Seeds.five37 (r1632 m) h130 h124 h67 (Seeds.swap_first h184) h43)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL68 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h43))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit6 (r1880 m) (Seeds.swap_last h181) h130 h161)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL289 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h43) (Seeds.swap_last h35))
    (fun h184 => t3649 ctx m h0 h14 h27 h35 h43 h124 h130 h138 h161 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL15 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) h161 h130 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t3650 ctx m h0 h14 h27 h35 h43 h83 h124 h130 h138 h161)
    (fun h125 => ctx.cL20 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130))

theorem t3652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL141 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_first h161) (Seeds.swap_first h43))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3648 ctx m h0 h7 h14 h27 h35 h43 h129 h138 h161)
    (fun h130 => t3651 ctx m h0 h7 h14 h27 h35 h43 h83 h130 h138 h161)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit61 (r2818 m) h157 (Seeds.swap_last h35) (Seeds.swap_first h27) h43 (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h158 => t3646 ctx m h0 h7 h27 h35 h43 h83 h138 h158)
    (fun h159 => Seeds.five2 (r3654 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t3652 ctx m h0 h7 h14 h27 h35 h43 h83 h138 h161)

theorem t3654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL309 (r26 m) (Seeds.swap_last h0) h31 h14 h43 (Seeds.swap_first h83) (Seeds.swap_last h138))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t3645 ctx m h0 h7 h14 h27 h34 h43 h83 h138)
    (fun h35 => t3653 ctx m h0 h7 h14 h27 h35 h43 h83 h138)

theorem L123 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  t3654 ctx m h0 h7 h14 h27 h43 h83 h138

theorem t3655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h130 : W130 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => ctx.cL300 (r3758 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_first h14) (Seeds.swap_last h157) (Seeds.swap_last h120) (Seeds.swap_last h27))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit60 (r685 m) h47 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => ctx.cL220 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h125) (Seeds.swap_first h0) (Seeds.swap_last h27))

theorem t3656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h79 : W79 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => Seeds.five32 (r566 m) (Seeds.swap_last h79) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit60 (r685 m) h47 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => ctx.cL220 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h125) (Seeds.swap_first h0) (Seeds.swap_last h27))

theorem t3657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3656 ctx m h0 h7 h14 h27 h47 h79 h130 h140)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t3655 ctx m h0 h7 h14 h27 h47 h130 h140 h157)
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t3657 ctx m h0 h7 h14 h27 h47 h130 h140 h159)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem L53 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h130 : W130 m) (h140 : W140 m) : False :=
  t3658 ctx m h0 h7 h14 h27 h47 h130 h140

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L51 ctx, L170 ctx, L50 ctx, L81 ctx, L257 ctx, L83 ctx, L123 ctx, L53 ctx⟩

end SevenDirections.Checked.B45
