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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 7. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B6

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  ct459 : ∀ m : Model G, W0 m → W7 m → W27 m → W61 m → W70 m → W185 m → False
  ct473 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W70 m → W185 m → False
  ct476 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W70 m → W79 m → W120 m → W185 m → False
  ct484 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W70 m → W80 m → W96 m → W120 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  ct554 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W65 m → W68 m → W123 m → W128 m → False
  ct566 : ∀ m : Model G, W0 m → W7 m → W17 m → W28 m → W65 m → W68 m → W123 m → W128 m → False

theorem t485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.six11 (r3446 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t485 ctx m h0 h7 h27 h70 h80 h97 h120 h127 h160 h185)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.five13 (r2432 m) (Seeds.swap_first h129) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => ctx.cL14 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => t486 ctx m h0 h7 h27 h65 h70 h80 h97 h120 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.ct484 m h0 h7 h16 h27 h65 h70 h80 h96 h120 h185)
    (fun h97 => t487 ctx m h0 h7 h27 h65 h70 h80 h97 h120 h185)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t489 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h81 : W81 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit100 (r2395 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h96)) h65 h16)
    (fun h97 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h98 => Seeds.unit80 (r3642 m) (Seeds.swap_last h129) (Seeds.swap_last h139) h0 (Seeds.swap_first h160) (Seeds.swap_last h81) (Seeds.swap_first h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit100 (r1798 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))
    (fun h32 => t489 ctx m h0 h16 h27 h32 h65 h81 h129 h139 h160 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL14 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t490 ctx m h0 h7 h16 h27 h65 h70 h81 h129 h139 h160 h185)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL14 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => t491 ctx m h0 h7 h16 h27 h65 h70 h81 h120 h139 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.five37 (r1886 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h96))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.five21 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h157 (Seeds.swap_last h96) h81)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit66 (r495 m) (Seeds.swap_first h65) (Seeds.swap_first h131) (Seeds.swap_first h142) (Seeds.swap_first h81))

theorem t494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t493 ctx m h0 h7 h16 h65 h70 h81 h96 h120 h142 h157)
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t494 ctx m h0 h7 h16 h27 h65 h70 h81 h120 h142 h157 h185)
    (fun h158 => ctx.cL14 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => ctx.cL36 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 h7 (Seeds.swap_first h142))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t492 ctx m h0 h7 h16 h27 h65 h70 h81 h120 h139 h185)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => t495 ctx m h0 h7 h16 h27 h65 h70 h81 h120 h142 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.ct476 m h0 h7 h16 h27 h65 h70 h79 h120 h185)
    (fun h80 => t488 ctx m h0 h7 h16 h27 h65 h70 h80 h120 h185)
    (fun h81 => t496 ctx m h0 h7 h16 h27 h65 h70 h81 h120 h185)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t498 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit61 (r633 m) (Seeds.swap_first h27) h97 (Seeds.swap_last h31) (Seeds.swap_first h158) h185)
    (fun h32 => Seeds.six11 (r3446 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t498 ctx m h0 h7 h16 h35 h65 h80 h124 h185)

theorem t500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => t499 ctx m h0 h7 h16 h27 h65 h70 h80 h97 h124 h158 h185)
    (fun h159 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => Seeds.six28 (r3176 m) (Seeds.swap_first h0) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => t500 ctx m h0 h7 h16 h27 h65 h70 h80 h97 h124 h185)
    (fun h81 => Seeds.six5 (r3362 m) (Seeds.swap_first h70) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t502 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r4296 m) (Seeds.swap_last h42) (Seeds.swap_first h124) (Seeds.swap_last h7) (Seeds.swap_first h185) (Seeds.swap_first h16))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.six63 (r3084 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h185))

theorem t503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t502 ctx m h0 h7 h16 h70 h79 h98 h124 h157 h185)
    (fun h158 => ctx.cL14 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) h98 h158)
    (fun h159 => Seeds.unit60 (r2045 m) h79 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t503 ctx m h0 h7 h16 h27 h31 h65 h70 h79 h98 h124 h185)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t504 ctx m h0 h7 h16 h27 h65 h70 h79 h98 h124 h138 h185)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r4296 m) (Seeds.swap_last h42) (Seeds.swap_first h124) (Seeds.swap_last h7) (Seeds.swap_first h185) (Seeds.swap_first h16))
    (fun h43 => ctx.cL20 (r3084 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h43) (Seeds.swap_first h31))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.six26 (r3920 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.six63 (r3084 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h185))

theorem t507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t506 ctx m h0 h7 h16 h27 h31 h65 h70 h81 h98 h124 h157 h185)
    (fun h158 => ctx.cL14 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) h98 h158)
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit100 (r1798 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t508 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => ctx.cL47 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h139) (Seeds.swap_first h27))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t507 ctx m h0 h7 h16 h27 h31 h65 h70 h81 h98 h124 h185)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t508 ctx m h7 h16 h27 h35 h65 h70 h98 h124 h185)

theorem t510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t505 ctx m h0 h7 h16 h27 h65 h70 h79 h98 h124 h185)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t509 ctx m h0 h7 h16 h27 h65 h70 h81 h98 h124 h185)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit80 (r3378 m) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h16) (Seeds.swap_first h124) h96 h185)
    (fun h97 => t501 ctx m h0 h7 h16 h27 h65 h70 h97 h124 h185)
    (fun h98 => t510 ctx m h0 h7 h16 h27 h65 h70 h98 h124 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t497 ctx m h0 h7 h16 h27 h65 h70 h120 h185)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL36 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t511 ctx m h0 h7 h16 h27 h65 h70 h124 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.ct473 m h0 h7 h14 h27 h65 h70 h185)
    (fun h15 => Seeds.unit59 (r2034 m) (Seeds.swap_last h27) h70 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h185))
    (fun h16 => t512 ctx m h0 h7 h16 h27 h65 h70 h185)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.ct459 m h0 h7 h27 h61 h70 h185)
    (fun h62 => ctx.cL20 (r3890 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h185) h62)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit6 (r3410 m) h185 (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h65 => t513 ctx m h0 h7 h27 h65 h70 h185)

theorem L243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h70 : W70 m) (h185 : W185 m) : False :=
  t514 ctx m h0 h7 h27 h70 h185

theorem t515 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h81 : W81 m) (h96 : W96 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit80 (r574 m) (Seeds.swap_first h28) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h0) (Seeds.swap_first h81) h14)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h96 : W96 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL6 (r1874 m) (Seeds.swap_last h81) h180 h96 (Seeds.swap_first h28))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => t515 ctx m h0 h7 h14 h28 h81 h96 h160 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h96 : W96 m) : False :=
  branch26 m
    (fun h156 => ctx.cL8 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h96 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit6 (r290 m) h96 h43 h159)
    (fun h160 => t516 ctx m h0 h7 h14 h28 h34 h43 h81 h96 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h101 : W101 m) (h124 : W124 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.five8 (r1254 m) (Seeds.swap_last h127) (Seeds.swap_first h14) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h130 => Seeds.unit60 (r675 m) h101 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h124 => t518 ctx m h0 h14 h28 h34 h67 h101 h124 h138 h156)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h101 : W101 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t519 ctx m h0 h14 h28 h34 h65 h67 h101 h138 h156)

theorem t521 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit58 (r458 m) (Seeds.swap_first h28) (Seeds.swap_last h160) h138 h101 (Seeds.swap_first h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => ctx.cL20 (r3194 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h183) h67)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => t520 ctx m h0 h7 h14 h28 h34 h67 h101 h138 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => t521 ctx m h7 h28 h34 h43 h67 h81 h101 h138 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit80 (r574 m) (Seeds.swap_first h28) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h0) (Seeds.swap_first h81) h14)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.five0 (r3420 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t523 ctx m h0 h7 h14 h28 h34 h71 h81 h121 h160)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.five3 (r3192 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h124 => Seeds.six24 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h183))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.five2 (r3170 m) (Seeds.swap_first h183) (Seeds.swap_first h81) (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => t524 ctx m h0 h7 h14 h28 h34 h43 h71 h81 h101 h138 h160 h183)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last h71) h34)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => t525 ctx m h0 h7 h14 h28 h34 h43 h71 h81 h101 h138 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r1832 m) (Seeds.swap_first h43) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h67 => t522 ctx m h0 h7 h14 h28 h34 h43 h67 h81 h101 h138)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL15 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h34))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t526 ctx m h0 h7 h14 h28 h34 h43 h71 h81 h101 h138)

theorem t528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => t517 ctx m h0 h7 h14 h28 h34 h43 h81 h96)
    (fun h97 => ctx.cL3 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h34))
    (fun h98 => ctx.cL6 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28) (Seeds.swap_last h7))
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t527 ctx m h0 h7 h14 h28 h34 h43 h81 h101 h138)

theorem t529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t528 ctx m h0 h7 h14 h28 h34 h43 h81 h138)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t530 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h96 : W96 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL6 (r1874 m) (Seeds.swap_last h81) h180 h96 (Seeds.swap_first h28))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => ctx.cL20 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t531 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h96 : W96 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t530 ctx m h7 h28 h34 h43 h81 h96 h127 h138 h160)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.five37 (r792 m) h34 h28 h129 (Seeds.swap_first h160) h81)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t532 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h96 : W96 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL8 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h96 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit6 (r290 m) h96 h43 h159)
    (fun h160 => t531 ctx m h7 h17 h28 h34 h43 h81 h96 h138 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t533 (_ctx : Inputs G) (m : Model G) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h124 => Seeds.unit111 (r2846 m) (Seeds.swap_first h156) (Seeds.swap_last h34) (Seeds.swap_first h43) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h17))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t533 ctx m h17 h28 h34 h43 h65 h67 h138 h156)

theorem t535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h81 : W81 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cK63 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.five37 (r792 m) h34 h28 h129 (Seeds.swap_first h160) h81)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => t534 ctx m h0 h7 h17 h28 h34 h43 h67 h138 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => t535 ctx m h0 h17 h28 h34 h67 h81 h138 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t537 (_ctx : Inputs G) (m : Model G) (h28 : W28 m) (h34 : W34 m) (h81 : W81 m) (h101 : W101 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r629 m) h81 h129 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h71 : W71 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six39 (r2966 m) (Seeds.swap_last h0) (Seeds.swap_first h138) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h71) (Seeds.swap_last h7))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t537 ctx m h28 h34 h81 h101 h129 h138)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r1832 m) (Seeds.swap_first h43) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h67 => t536 ctx m h0 h7 h17 h28 h34 h43 h67 h81 h138)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL15 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h34))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t538 ctx m h0 h7 h17 h28 h34 h71 h81 h101 h138)

theorem t540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => t532 ctx m h7 h17 h28 h34 h43 h81 h96 h138)
    (fun h97 => ctx.cL3 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h34))
    (fun h98 => ctx.cL6 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28) (Seeds.swap_last h7))
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t539 ctx m h0 h7 h17 h28 h34 h43 h81 h101 h138)

theorem t541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.five13 (r1134 m) (Seeds.swap_last h28) h138 (Seeds.swap_first h43) (Seeds.swap_last h17) (Seeds.swap_last h80))
    (fun h81 => t540 ctx m h0 h7 h17 h28 h34 h43 h81 h138)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t529 ctx m h0 h7 h14 h28 h34 h43 h138)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t541 ctx m h0 h7 h17 h28 h34 h43 h138)

theorem t543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t542 ctx m h0 h7 h28 h34 h43 h138)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem L24 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h138 : W138 m) : False :=
  t543 ctx m h0 h7 h28 h34 h138

theorem t544 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL36 (r2342 m) (Seeds.swap_first h156) (Seeds.swap_first h123) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL36 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h44) (Seeds.swap_first h123) h7)
    (fun h159 => ctx.cL36 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h160 => ctx.cL263 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h185) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => ctx.cL36 (r4116 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem t545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five3 (r920 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h44) (Seeds.swap_first h184))
    (fun h185 => t544 ctx m h7 h28 h44 h65 h123 h185)

theorem t546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t545 ctx m h0 h7 h15 h28 h44 h65 h123)

theorem t547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t546 ctx m h0 h7 h15 h28 h44 h123)
    (fun h16 => ctx.cL263 m h0 h7 h16 h44 h123)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L44 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h123 : W123 m) : False :=
  t547 ctx m h0 h7 h28 h44 h123

theorem L25 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h99 : W99 m) : False :=
  Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99))

theorem t548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit59 (r104 m) h182 h42 h100 h7 h33)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => L44 ctx m h0 h7 h28 h44 h123)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => Seeds.five13 (r3782 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))

theorem t549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => t548 ctx m h0 h7 h15 h28 h33 h79 h100 h123 h128 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.five3 (r1488 m) h0 h68 h185 (Seeds.swap_first h28))

theorem t550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t549 ctx m h0 h7 h15 h28 h33 h65 h68 h79 h100 h123 h128)
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t551 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r2028 m) (Seeds.swap_last h28) h82 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h184))
    (fun h185 => Seeds.five3 (r1488 m) h0 h68 h185 (Seeds.swap_first h28))

theorem t552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t550 ctx m h0 h7 h15 h28 h33 h65 h68 h79 h123 h128)
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t551 ctx m h0 h7 h15 h28 h65 h68 h82 h123)
    (fun h83 => ctx.cL15 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65 h0)

theorem t553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h68 : W68 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six42 (r2666 m) (Seeds.swap_last (Seeds.swap_first h68)) h65 (Seeds.swap_last h79) (Seeds.swap_last h15) (Seeds.swap_last h35) h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t551 ctx m h0 h7 h15 h28 h65 h68 h82 h123)
    (fun h83 => ctx.cL15 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65 h0)

theorem t554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t552 ctx m h0 h7 h15 h28 h33 h65 h68 h123 h128)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => t553 ctx m h0 h7 h15 h28 h35 h65 h68 h123)

theorem t555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h42 : W42 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => ctx.cL10 (r438 m) (Seeds.swap_last h79) h42 (Seeds.swap_first h100) (Seeds.swap_first h138) (Seeds.swap_last h123))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => Seeds.unit72 (r2813 m) (Seeds.swap_last h68) (Seeds.swap_last h141) h79 (Seeds.swap_last (Seeds.swap_first h123)) h100)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h42 : W42 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.five13 (r504 m) h68 (Seeds.swap_last h42) (Seeds.swap_first h100) h28 (Seeds.swap_last h159))
    (fun h160 => L44 ctx (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => t555 ctx m h0 h17 h42 h68 h79 h100 h123 h161)

theorem t557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => t556 ctx m h0 h7 h17 h28 h33 h42 h65 h68 h79 h100 h123)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => L44 ctx m h0 h7 h28 h44 h123)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t557 ctx m h0 h7 h17 h28 h33 h65 h68 h79 h100 h123)
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t559 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h68 : W68 m) (h81 : W81 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.six5 (r1560 m) h46 (Seeds.swap_first h138) h68 h182 (Seeds.swap_last h17) (Seeds.swap_first h7))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.six58 (r312 m) h184 (Seeds.swap_last h0) h65 (Seeds.swap_last h138) (Seeds.swap_first h17) (Seeds.swap_last h68) (Seeds.swap_first h46) h28)
    (fun h185 => Seeds.five3 (r1488 m) h0 h68 h185 (Seeds.swap_first h28))

theorem t560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h81 : W81 m) (h123 : W123 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit82 (r4718 m) (Seeds.swap_first h7) (Seeds.swap_last h17) h138 (Seeds.swap_first h43) (Seeds.swap_first h81) (Seeds.swap_last h128))
    (fun h44 => L44 ctx m h0 h7 h28 h44 h123)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t559 ctx m h0 h7 h17 h28 h46 h65 h68 h81 h123 h138)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t561 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h81 : W81 m) (h100 : W100 m) (h123 : W123 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.six17 (r2556 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.five3 (r1488 m) h0 h68 h185 (Seeds.swap_first h28))

theorem t562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h81 : W81 m) (h123 : W123 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.six33 (r2942 m) (Seeds.swap_first h28) (Seeds.swap_last h68) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h33) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t561 ctx m h0 h17 h28 h65 h68 h81 h100 h123 h128 h139)
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h81 : W81 m) (h123 : W123 m) (h128 : W128 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t560 ctx m h0 h7 h17 h28 h65 h68 h81 h123 h128 h138)
    (fun h139 => t562 ctx m h0 h7 h17 h28 h33 h65 h68 h81 h123 h128 h139)
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h81 : W81 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h160 => L44 ctx (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => t563 ctx m h0 h7 h17 h28 h33 h65 h68 h81 h123 h128 h161)

theorem t565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h68 : W68 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t558 ctx m h0 h7 h17 h28 h33 h65 h68 h79 h123)
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => t564 ctx m h0 h7 h17 h28 h33 h65 h68 h81 h123 h128)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL15 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65 h0)

theorem t566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t565 ctx m h0 h7 h17 h28 h33 h65 h68 h123 h128)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit60 (r3528 m) (Seeds.swap_last h123) h17 h35)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L243 ctx, L24 ctx, L44 ctx, L25 ctx, t554 ctx, t566 ctx⟩

end SevenDirections.Checked.B6
