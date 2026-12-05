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
import FourLabels17
import FourLabels18
import FourLabels19
import FourLabels20
import FourLabels21
import FourLabels22
import FourLabels23
import FourLabels24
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

/-! Conditional deductions for the seven-point chord proof, block 6. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B5

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL2 : ∀ m : Model G, W0 m → W7 m → W25 m → W80 m → W124 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  ct401 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W70 m → W79 m → W127 m → W157 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct459 : ∀ m : Model G, W0 m → W7 m → W27 m → W61 m → W70 m → W185 m → False
  ct473 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W70 m → W185 m → False
  ct476 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W70 m → W79 m → W120 m → W185 m → False
  ct484 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W70 m → W80 m → W96 m → W120 m → W185 m → False

theorem t402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL6 (r3446 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h127 => ctx.ct401 m h0 h7 h14 h27 h31 h70 h79 h127 h157 h185)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL6 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129) (Seeds.swap_first h185))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t402 ctx m h0 h7 h14 h27 h31 h70 h79 h157 h185)
    (fun h158 => Seeds.unit72 (r675 m) h27 (Seeds.swap_last h185) (Seeds.swap_last h158) (Seeds.swap_last h79) h31)
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t404 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.five34 (r3852 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h185) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h99)) h27)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL8 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem t405 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.six5 (r408 m) (Seeds.swap_last h185) h79 h35 h14 (Seeds.swap_last h98) (Seeds.swap_last h61))
    (fun h99 => t404 ctx m h7 h14 h27 h35 h70 h79 h99 h185)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t403 ctx m h0 h7 h14 h27 h31 h70 h79 h185)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t405 ctx m h7 h14 h27 h35 h61 h70 h79 h185)

theorem t407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h70 : W70 m) (h79 : W79 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.five36 (r758 m) h27 h15 h125 (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h70 : W70 m) (h79 : W79 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h141 => t407 ctx m h0 h7 h15 h27 h70 h79 h141 h185)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit107 (r642 m) (Seeds.swap_last h129) (Seeds.swap_first h185) h32 h7 h99)
    (fun h100 => t408 ctx m h0 h7 h15 h27 h32 h70 h79 h100 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t410 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h79 : W79 m) (h98 : W98 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t411 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h27 : W27 m) (h61 : W61 m) (h79 : W79 m) (h99 : W99 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.five40 (r2574 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h185) h99 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit100 (r1793 m) h185 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h99))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h35 : W35 m) (h61 : W61 m) (h79 : W79 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t410 ctx m h0 h7 h15 h27 h79 h98 h129 h185)
    (fun h99 => t411 ctx m h0 h15 h27 h61 h79 h99 h129 h185)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h129 h31)
    (fun h32 => t409 ctx m h0 h7 h15 h27 h32 h61 h70 h79 h129 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t412 ctx m h0 h7 h15 h27 h35 h61 h79 h129 h185)

theorem t414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h79 : W79 m) (h100 : W100 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.five32 (r26 m) h31 h27 h79 h140 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h141 => ctx.cL47 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h142 => Seeds.five35 (r4142 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h79 : W79 m) (h131 : W131 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.five32 m h7 h15 h98 h157 h185)
    (fun h99 => Seeds.six24 (r852 m) h15 h79 (Seeds.swap_first h7) h99 h31 (Seeds.swap_first h0))
    (fun h100 => t414 ctx m h0 h15 h27 h31 h79 h100 h131 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h79 : W79 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t415 ctx m h0 h7 h15 h27 h31 h61 h79 h131 h157 h185)
    (fun h158 => Seeds.unit72 (r675 m) h27 (Seeds.swap_last h185) (Seeds.swap_last h158) (Seeds.swap_last h79) h31)
    (fun h159 => Seeds.unit60 (r2045 m) h79 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t417 (_ctx : Inputs G) (m : Model G) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h79 : W79 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit66 (r511 m) (Seeds.swap_first h27) (Seeds.swap_first h140) (Seeds.swap_first h185) h99)
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h79 : W79 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t417 ctx m h27 h32 h61 h79 h140 h185)
    (fun h141 => ctx.cL47 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t416 ctx m h0 h7 h15 h27 h31 h61 h79 h131 h185)
    (fun h32 => t418 ctx m h0 h7 h15 h27 h32 h61 h79 h131 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t413 ctx m h0 h7 h15 h27 h61 h70 h79 h129 h185)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t419 ctx m h0 h7 h15 h27 h61 h70 h79 h131 h185)

theorem t421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h98 : W98 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.six63 (r3084 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h185))
    (fun h125 => Seeds.five21 (r3840 m) (Seeds.swap_first h70) (Seeds.swap_last h31) (Seeds.swap_first h47) (Seeds.swap_first h7) (Seeds.swap_last h125))

theorem t422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h138 : W138 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL2 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h138) h27 (Seeds.swap_last h79))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t421 ctx m h0 h7 h27 h31 h47 h70 h98 h138 h157 h185)

theorem t423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t422 ctx m h0 h7 h16 h27 h31 h70 h79 h98 h138 h157 h185)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2045 m) h79 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h70 : W70 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six73 (r440 m) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h98) h185 (Seeds.swap_first h16) (Seeds.swap_first h35))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL3 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h0) (Seeds.swap_first h159))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h70 : W70 m) (h98 : W98 m) (h138 : W138 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t424 ctx m h0 h7 h16 h35 h70 h98 h124 h138 h159 h185)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h70 : W70 m) (h98 : W98 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => t425 ctx m h0 h7 h16 h27 h35 h70 h98 h138 h159 h185)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL2 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h138) h27 (Seeds.swap_last h79))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => t426 ctx m h0 h7 h16 h27 h35 h45 h70 h98 h138 h185)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL6 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h138)

theorem t428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t423 ctx m h0 h7 h16 h27 h31 h70 h79 h98 h138 h185)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t427 ctx m h0 h7 h16 h27 h35 h70 h79 h98 h138 h185)

theorem t429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t428 ctx m h0 h7 h16 h27 h70 h79 h98 h138 h185)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit73 (r3724 m) (Seeds.swap_first h158) (Seeds.swap_last h99) (Seeds.swap_first h70) (Seeds.swap_first h0) h124 h61)
    (fun h125 => Seeds.six85 (r3200 m) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h99)) h185 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.five21 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h42))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit72 (r4296 m) (Seeds.swap_last h42) (Seeds.swap_first h124) (Seeds.swap_last h7) (Seeds.swap_first h185) (Seeds.swap_first h16))
    (fun h125 => Seeds.six85 (r3200 m) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h99)) h185 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t431 ctx m h0 h7 h16 h27 h42 h61 h70 h79 h99 h160 h185)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 h44)
    (fun h45 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.five34 (r126 m) h0 h79 h27 h47 h160)

theorem t433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL47 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h158 => t430 ctx m h0 h7 h16 h27 h61 h70 h79 h99 h158 h185)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t432 ctx m h0 h7 h16 h27 h61 h70 h79 h99 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t429 ctx m h0 h7 h16 h27 h70 h79 h98 h185)
    (fun h99 => t433 ctx m h0 h7 h16 h27 h61 h70 h79 h99 h185)
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t406 ctx m h0 h7 h14 h27 h61 h70 h79 h185)
    (fun h15 => t420 ctx m h0 h7 h15 h27 h61 h70 h79 h185)
    (fun h16 => t434 ctx m h0 h7 h16 h27 h61 h70 h79 h185)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h70 : W70 m) (h98 : W98 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))

theorem t437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h70 : W70 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t436 ctx m h0 h7 h14 h27 h70 h98 h120 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => t437 ctx m h0 h7 h14 h27 h70 h98 h120 h140)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t438 ctx m h0 h7 h14 h27 h61 h70 h81 h120 h140 h157 h185)
    (fun h15 => Seeds.unit60 (r2789 m) h157 h15 (Seeds.swap_first h81))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit59 (r1659 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h120)) h61 h142 (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => t439 ctx m h0 h7 h27 h61 h70 h81 h120 h140 h157 h185)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => t440 ctx m h0 h7 h61 h70 h81 h120 h142 h157 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t442 (_ctx : Inputs G) (m : Model G) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.five2 (r984 m) h120 h27 h160 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h120 : W120 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h15 => Seeds.six80 (r126 m) h7 h61 h160 h185 h0 h97 (Seeds.swap_first h15))
    (fun h16 => t442 ctx m h16 h27 h32 h81 h97 h120 h160 h185)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t443 ctx m h0 h7 h27 h32 h61 h70 h81 h97 h120 h160 h185)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit100 (r1798 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))
    (fun h32 => t444 ctx m h0 h7 h27 h32 h61 h70 h81 h120 h160 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t441 ctx m h0 h7 h27 h61 h70 h81 h120 h157 h185)
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => t445 ctx m h0 h7 h27 h61 h70 h81 h120 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h98 : W98 m) (h124 : W124 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit59 (r3098 m) h70 (Seeds.swap_first h157) (Seeds.swap_last h98) (Seeds.swap_first h124) (Seeds.swap_first h42))
    (fun h43 => ctx.cL2 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h43) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h47 => Seeds.six63 (r3084 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h185))

theorem t448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t447 ctx m h0 h7 h27 h31 h70 h98 h124 h157 h185)
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit100 (r1798 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t449 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.six6 (r3638 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h27) (Seeds.swap_first h35) (Seeds.swap_first h16) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h139 => ctx.cL47 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h139) (Seeds.swap_first h27))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h15 => Seeds.unit60 (r2789 m) h157 h15 (Seeds.swap_first h81))
    (fun h16 => t449 ctx m h7 h16 h27 h35 h43 h70 h81 h98 h157 h185)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit59 (r3098 m) h70 (Seeds.swap_first h157) (Seeds.swap_last h98) (Seeds.swap_first h124) (Seeds.swap_first h42))
    (fun h43 => t450 ctx m h0 h7 h27 h35 h43 h70 h81 h98 h157 h185)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h47 => ctx.cL16 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47) h7)

theorem t452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t451 ctx m h0 h7 h27 h35 h70 h81 h98 h124 h157 h185)
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t448 ctx m h0 h7 h27 h31 h70 h81 h98 h124 h185)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t452 ctx m h0 h7 h27 h35 h70 h81 h98 h124 h185)

theorem t454 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h81 : W81 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h140 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h70 : W70 m) (h81 : W81 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t454 ctx m h7 h15 h27 h32 h81 h100 h185)
    (fun h16 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h81 : W81 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five35 m h7 h31 h81 h100 h185)
    (fun h32 => t455 ctx m h0 h7 h27 h32 h70 h81 h100 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.six5 (r3362 m) (Seeds.swap_first h70) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => t453 ctx m h0 h7 h27 h70 h81 h98 h124 h185)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => t456 ctx m h0 h7 h27 h70 h81 h100 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t446 ctx m h0 h7 h27 h61 h70 h81 h120 h185)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t457 ctx m h0 h7 h27 h61 h70 h81 h124 h185)
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem t459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h70 : W70 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t435 ctx m h0 h7 h27 h61 h70 h79 h185)
    (fun h80 => ctx.cL20 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h81 => t458 ctx m h0 h7 h27 h61 h70 h81 h185)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h127 : W127 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.six65 (r2174 m) h157 h14 h7 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h79) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h27))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.five2 (r3914 m) (Seeds.swap_first h185) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => t460 ctx m h0 h7 h14 h27 h31 h65 h70 h79 h127 h157 h185)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL6 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129) (Seeds.swap_first h185))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t461 ctx m h0 h7 h14 h27 h31 h65 h70 h79 h157 h185)
    (fun h158 => Seeds.unit72 (r675 m) h27 (Seeds.swap_last h185) (Seeds.swap_last h158) (Seeds.swap_last h79) h31)
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.five21 (r392 m) h79 h70 h0 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit72 (r3493 m) (Seeds.swap_last (Seeds.swap_first h27)) h14 h35 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h157))
    (fun h158 => t463 ctx m h0 h7 h27 h65 h70 h79 h158 h185)
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t462 ctx m h0 h7 h14 h27 h31 h65 h70 h79 h185)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t464 ctx m h0 h7 h14 h27 h35 h65 h70 h79 h185)

theorem t466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.five36 (r3846 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h185) (Seeds.swap_last h42) (Seeds.swap_last h65) (Seeds.swap_first h27))
    (fun h43 => Seeds.unit52 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h157 h43)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.six26 (r3920 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h46 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h47 => Seeds.six63 (r3084 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h185))

theorem t467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h127 : W127 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t466 ctx m h0 h14 h27 h31 h65 h70 h81 h98 h124 h157 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r635 m) h81 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h127 => t467 ctx m h0 h7 h14 h27 h31 h65 h70 h81 h98 h127 h157 h185)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL6 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129) (Seeds.swap_first h185))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => t468 ctx m h0 h7 h14 h27 h31 h65 h70 h81 h98 h157 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five35 m h7 h31 h81 h100 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t470 (_ctx : Inputs G) (m : Model G) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.five36 (r3846 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h185) (Seeds.swap_last h42) (Seeds.swap_last h65) (Seeds.swap_first h27))
    (fun h43 => Seeds.unit61 (r2818 m) h157 (Seeds.swap_last h35) (Seeds.swap_first h27) h43 (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.six26 (r3920 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => Seeds.unit52 (r3386 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t469 ctx m h0 h7 h14 h27 h31 h65 h70 h81 h157 h185)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t470 ctx m h14 h27 h35 h65 h70 h81 h157 h185)

theorem t472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t471 ctx m h0 h7 h14 h27 h65 h70 h81 h157 h185)
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t465 ctx m h0 h7 h14 h27 h65 h70 h79 h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t472 ctx m h0 h7 h14 h27 h65 h70 h81 h185)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit80 (r1940 m) h0 (Seeds.swap_last h65) (Seeds.swap_first h35) (Seeds.swap_first h120) h79 h142)

theorem t475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t474 ctx m h0 h7 h27 h65 h70 h79 h96 h120 h142)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => t475 ctx m h0 h7 h16 h27 h65 h70 h79 h120 h142 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cK54 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 h129 h185 h157)
    (fun h158 => ctx.cL14 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => Seeds.unit98 (r1684 m) (Seeds.swap_last h70) h185 h141 (Seeds.swap_last h65) h47 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit107 (r3595 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h65) h47 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t477 ctx m h0 h27 h47 h65 h70 h80 h120 h129 h141 h185)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.six5 (r3782 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h32) (Seeds.swap_first h131))

theorem t479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r974 m) h27 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h43 => ctx.cK63 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.six31 (r2598 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h185) h65 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t478 ctx m h0 h16 h27 h32 h47 h65 h70 h80 h96 h120 h141 h185)

theorem t480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit100 (r2395 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h96)) h65 h16)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t479 ctx m h0 h7 h16 h27 h32 h65 h70 h80 h96 h120 h141 h185)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.six29 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h35) (Seeds.swap_last h70) h157 h141 h129)
    (fun h158 => ctx.cL14 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.five13 (r3972 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t481 ctx m h0 h27 h35 h65 h70 h80 h120 h129 h141 h185)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t482 ctx m h0 h27 h35 h65 h70 h80 h120 h141 h185)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t480 ctx m h0 h7 h16 h27 h32 h65 h70 h80 h96 h120 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t483 ctx m h0 h7 h16 h27 h35 h65 h70 h80 h120 h185)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t459 ctx, t473 ctx, t476 ctx, t484 ctx⟩

end SevenDirections.Checked.B5
