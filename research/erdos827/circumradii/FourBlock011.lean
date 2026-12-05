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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 12. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B11

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  ct896 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W45 m → W96 m → W120 m → W127 m → W142 m → W159 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  ct981 : ∀ m : Model G, W0 m → W7 m → W15 m → W47 m → W128 m → W141 m → False

theorem t897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h45 : W45 m) (h81 : W81 m) (h96 : W96 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.ct896 m h0 h7 h15 h26 h45 h96 h120 h127 h142 h159 h184)
    (fun h121 => Seeds.unit58 (r461 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h121) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL14 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h45 : W45 m) (h81 : W81 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => t897 ctx m h0 h7 h15 h26 h45 h81 h96 h127 h142 h159 h184)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit66 (r271 m) (Seeds.swap_first h45) (Seeds.swap_first h127) h184 h101)

theorem t899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h45 : W45 m) (h81 : W81 m) (h142 : W142 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t898 ctx m h0 h7 h15 h26 h45 h81 h127 h142 h159 h184)
    (fun h128 => Seeds.five7 (r240 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_last h128) h159 h184)
    (fun h129 => ctx.cL20 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h45 : W45 m) (h81 : W81 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h180) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h26))
    (fun h181 => ctx.cL74 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t899 ctx m h0 h7 h15 h26 h45 h81 h142 h159 h184)
    (fun h185 => Seeds.unit100 (r3697 m) (Seeds.swap_last h15) h26 (Seeds.swap_first h142) (Seeds.swap_first h185) h0)

theorem t901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h45 : W45 m) (h81 : W81 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL36 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h26 => t900 ctx m h0 h7 h15 h26 h45 h81 h142 h159)
    (fun h27 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h45 : W45 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h15))
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => t901 ctx m h0 h7 h15 h45 h81 h142 h159)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit52 (r1634 m) (Seeds.swap_last (Seeds.swap_first h15)) h142 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h45))

theorem t903 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h79 : W79 m) (h96 : W96 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.six86 (r2186 m) (Seeds.swap_last h64) h16 (Seeds.swap_first h126) h142 h7 h79)
    (fun h65 => Seeds.five37 (r1560 m) (Seeds.swap_first h7) h142 (Seeds.swap_last h65) h79 (Seeds.swap_last h35))

theorem t904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) (h126 : W126 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL36 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h26 => Seeds.six11 (r2600 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h27 => t903 ctx m h7 h16 h27 h35 h79 h96 h126 h142)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => t904 ctx m h0 h7 h16 h35 h45 h79 h96 h126 h142 h159)
    (fun h127 => Seeds.five37 (r1886 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL89 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_last h67) (Seeds.swap_first h7))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five21 (r3168 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h101) h69 (Seeds.swap_last h16))
    (fun h70 => Seeds.unit60 (r1344 m) h124 h70 h101)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL36 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => t906 ctx m h0 h7 h16 h27 h45 h101 h124 h126 h142)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit80 (r814 m) (Seeds.swap_first h142) (Seeds.swap_first h159) (Seeds.swap_last h79) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0))
    (fun h121 => Seeds.five13 (r4088 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL14 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t907 ctx m h0 h7 h16 h45 h101 h124 h126 h142 h159)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit80 (r814 m) (Seeds.swap_first h142) (Seeds.swap_first h159) (Seeds.swap_last h79) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL14 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit92 (r634 m) h79 h142 (Seeds.swap_last h180) h45 (Seeds.swap_first h16) h61)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => t909 ctx m h0 h35 h45 h64 h79 h127 h142 h159)
    (fun h65 => Seeds.five37 (r1560 m) (Seeds.swap_first h7) h142 (Seeds.swap_last h65) h79 (Seeds.swap_last h35))

theorem t911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => t910 ctx m h0 h7 h16 h35 h45 h79 h127 h142 h159 h180)
    (fun h181 => ctx.cL74 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit66 (r271 m) (Seeds.swap_first h45) (Seeds.swap_first h127) h184 h101)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => t908 ctx m h0 h7 h16 h35 h45 h79 h101 h126 h142 h159)
    (fun h127 => t911 ctx m h0 h7 h16 h35 h45 h79 h101 h127 h142 h159)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL20 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h79 : W79 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t905 ctx m h0 h7 h16 h35 h45 h79 h96 h142 h159)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t912 ctx m h0 h7 h16 h35 h45 h79 h101 h142 h159)

theorem t914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t913 ctx m h0 h7 h16 h35 h45 h79 h142 h159)
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h45 : W45 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) h31)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t914 ctx m h0 h7 h16 h35 h45 h142 h159)

theorem t916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t902 ctx m h0 h7 h15 h45 h142 h159)
    (fun h16 => t915 ctx m h0 h7 h16 h45 h142 h159)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L160 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h142 : W142 m) (h159 : W159 m) : False :=
  t916 ctx m h0 h7 h45 h142 h159

theorem t917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.six26 (r2330 m) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h80) h143)
    (fun h81 => ctx.cL20 (r1212 m) h46 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.five6 (r240 m) (Seeds.swap_last h0) h25 h71 h83 (Seeds.swap_last h122))

theorem t918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL20 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => t917 ctx m h0 h7 h15 h25 h46 h62 h71 h122 h127 h143 h159)

theorem t919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t918 ctx m h0 h7 h15 h25 h46 h62 h71 h122 h127 h159)
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => Seeds.five0 (r384 m) h0 h32 (Seeds.swap_first h122) h161)

theorem t920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t919 ctx m h0 h7 h15 h25 h32 h46 h62 h71 h122 h127)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL15 (r26 m) (Seeds.swap_last h0) h32 h130 (Seeds.swap_last h122))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) h122 h46)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL15 (r26 m) (Seeds.swap_last h0) h32 h130 (Seeds.swap_last h122))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h99 : W99 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => t921 ctx m h0 h7 h17 h25 h32 h46 h71 h122 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => Seeds.five0 (r384 m) h0 h32 (Seeds.swap_first h122) h161)

theorem t923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t922 ctx m h0 h7 h17 h25 h32 h46 h71 h99 h122)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))

theorem t924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t920 ctx m h0 h7 h15 h25 h32 h46 h62 h71 h122)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t923 ctx m h0 h7 h17 h25 h32 h46 h71 h122)

theorem t925 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r2508 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h33) h81)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => L160 ctx (r2294 m) (Seeds.swap_first h33) (Seeds.swap_first h25) (Seeds.swap_last h122) h7 (Seeds.swap_first h143))

theorem t926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t925 ctx m h7 h25 h33 h46 h62 h81 h122)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.five6 (r240 m) (Seeds.swap_last h0) h25 h71 h83 (Seeds.swap_last h122))

theorem t927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) h122 h46)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t926 ctx m h0 h7 h14 h25 h33 h46 h62 h71 h122)
    (fun h15 => ctx.cL20 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t927 ctx m h0 h7 h17 h25 h33 h46 h71 h122)

theorem t929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t924 ctx m h0 h7 h25 h32 h46 h62 h71 h122)
    (fun h33 => t928 ctx m h0 h7 h25 h33 h46 h62 h71 h122)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL8 (r2192 m) (Seeds.swap_first h61) h71 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t929 ctx m h0 h7 h25 h46 h62 h71 h122)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL16 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0 (Seeds.swap_last h71))
    (fun h65 => ctx.cL15 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0) (Seeds.swap_last h71))

theorem t931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h81 : W81 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.five21 (r1632 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h81) h46 (Seeds.swap_last h29))
    (fun h127 => Seeds.five36 (r434 m) (Seeds.swap_last h98) (Seeds.swap_last h7) (Seeds.swap_first h71) h138 (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five13 (r890 m) h138 (Seeds.swap_first h0) h130 h31 (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => t931 ctx m h0 h7 h29 h31 h46 h71 h81 h98 h138)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)

theorem t933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h98 : W98 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t932 ctx m h0 h7 h29 h31 h46 h71 h81 h98 h122)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t934 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.six86 (r3608 m) (Seeds.swap_last h15) h29 (Seeds.swap_last h156) (Seeds.swap_last h122) (Seeds.swap_last h0) h7)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))

theorem t935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h71 : W71 m) (h101 : W101 m) (h122 : W122 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => t934 ctx m h0 h7 h29 h46 h80 h101 h122 h156)
    (fun h81 => Seeds.five21 (r1632 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h81) h46 (Seeds.swap_last h29))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h101 : W101 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => t935 ctx m h0 h7 h29 h46 h71 h101 h122 h126 h156)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit111 (r3529 m) (Seeds.swap_first h122) h156 h130 h101 (Seeds.swap_last (Seeds.swap_first h7)) h31)
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h71 : W71 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL8 (r2192 m) (Seeds.swap_first h61) h71 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => ctx.cL66 (r1112 m) h122 h138 h160 (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h63 => ctx.cL152 (r1112 m) h122 h138 h160 (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h64 => ctx.cL16 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0 (Seeds.swap_last h71))
    (fun h65 => ctx.cL15 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0) (Seeds.swap_last h71))

theorem t938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h71 : W71 m) (h81 : W81 m) (h122 : W122 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => t937 ctx m h0 h7 h71 h81 h122 h138 h160)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)

theorem t939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.five37 (r902 m) h122 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h80))
    (fun h81 => t938 ctx m h0 h7 h46 h71 h81 h122 h160)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h101 : W101 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => t936 ctx m h0 h7 h29 h31 h46 h71 h101 h122 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t939 ctx m h0 h7 h29 h46 h71 h122 h160)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => t933 ctx m h0 h7 h29 h31 h46 h71 h98 h122)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t940 ctx m h0 h7 h29 h31 h46 h71 h101 h122)

theorem t942 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h122 : W122 m) : False :=
  branch26 m
    (fun h156 => Seeds.six86 (r3608 m) (Seeds.swap_last h15) h29 (Seeds.swap_last h156) (Seeds.swap_last h122) (Seeds.swap_last h0) h7)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.five37 (r902 m) h122 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h80))
    (fun h161 => Seeds.five0 (r384 m) h0 h32 (Seeds.swap_first h122) h161)

theorem t943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h101 : W101 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => t942 ctx m h0 h7 h15 h29 h32 h46 h80 h122)
    (fun h81 => Seeds.five2 (r4116 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h101 : W101 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t943 ctx m h0 h7 h15 h29 h32 h46 h71 h101 h122)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))

theorem t945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch16 m
    (fun h96 => Seeds.five13 (r1118 m) h122 (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h32) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t944 ctx m h0 h7 h29 h32 h46 h71 h101 h122)

theorem t946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t941 ctx m h0 h7 h29 h31 h46 h71 h122)
    (fun h32 => t945 ctx m h0 h7 h29 h32 h46 h71 h122)
    (fun h33 => ctx.cL165 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) h33 (Seeds.swap_last h71))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t930 ctx m h0 h7 h25 h46 h71 h122)
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit60 (r2101 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t946 ctx m h0 h7 h29 h46 h71 h122)

theorem L179 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h71 : W71 m) (h122 : W122 m) : False :=
  t947 ctx m h0 h7 h46 h71 h122

theorem t948 (ctx : Inputs G) (m : Model G) (h25 : W25 m) (h35 : W35 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL115 (r1136 m) (Seeds.swap_last h122) h156 h143 (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h181 => Seeds.six5 (r3144 m) h130 (Seeds.swap_first h181) (Seeds.swap_last h46) h101 (Seeds.swap_last h143) (Seeds.swap_first h122))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.six39 (r1514 m) h25 (Seeds.swap_first h183) (Seeds.swap_first h35) (Seeds.swap_last h156) (Seeds.swap_first h46) h62)
    (fun h184 => ctx.cL15 (r392 m) h62 (Seeds.swap_last h80) (Seeds.swap_last h184) (Seeds.swap_first h122))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.five2 (r3602 m) (Seeds.swap_first h46) (Seeds.swap_first h80) (Seeds.swap_last h96) (Seeds.swap_last h156))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit100 (r1788 m) (Seeds.swap_first h62) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15) h99)
    (fun h100 => Seeds.unit6 (r1034 m) (Seeds.swap_last h156) h46 h100)
    (fun h101 => t948 ctx m h25 h35 h46 h62 h80 h101 h122 h130 h143 h156)

theorem t950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.five6 (r1638 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) h122 h62 (Seeds.swap_first h32))
    (fun h33 => ctx.cL24 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) (Seeds.swap_last h15) (Seeds.swap_last h33) h122)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t949 ctx m h0 h7 h15 h25 h35 h46 h62 h80 h122 h130 h143 h156)

theorem t951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit6 (r3398 m) h143 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t950 ctx m h0 h7 h15 h25 h46 h62 h80 h122 h130 h143 h156)
    (fun h131 => ctx.cL15 (r3032 m) (Seeds.swap_first h122) h143 h131 (Seeds.swap_first h0))

theorem t952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t951 ctx m h0 h7 h15 h25 h46 h62 h80 h122 h143 h156)
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => Seeds.five35 (r1230 m) (Seeds.swap_last h15) (Seeds.swap_last h156) (Seeds.swap_first h7) (Seeds.swap_last h29) h62)

theorem t953 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit58 (r1905 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h46) (Seeds.swap_first h62) (Seeds.swap_last h100))
    (fun h101 => Seeds.six5 (r3144 m) h130 (Seeds.swap_first h181) (Seeds.swap_last h46) h101 (Seeds.swap_last h143) (Seeds.swap_first h122))

theorem t954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => t953 ctx m h0 h25 h46 h62 h80 h122 h130 h143 h159 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL15 (r392 m) h62 (Seeds.swap_last h80) (Seeds.swap_last h184) (Seeds.swap_first h122))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h27 : W27 m) (h46 : W46 m) (h62 : W62 m) (h100 : W100 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five13 (r4044 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h32 => Seeds.five6 (r1638 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) h122 h62 (Seeds.swap_first h32))
    (fun h33 => ctx.cL24 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) (Seeds.swap_last h15) (Seeds.swap_last h33) h122)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem t956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h27 : W27 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => t955 ctx m h0 h15 h27 h46 h62 h100 h122 h130 h143)
    (fun h101 => ctx.cL14 (r2936 m) (Seeds.swap_last (Seeds.swap_first h62)) h101 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem t957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h130 : W130 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t954 ctx m h0 h7 h25 h46 h62 h80 h122 h130 h143 h159)
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => t956 ctx m h0 h15 h27 h46 h62 h80 h122 h130 h143 h159)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.six26 (r2330 m) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h80) h143)
    (fun h128 => Seeds.unit6 (r3398 m) h143 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.five17 (r506 m) h80 h7 (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => t957 ctx m h0 h7 h15 h46 h62 h80 h122 h130 h143 h159)
    (fun h131 => ctx.cL15 (r3032 m) (Seeds.swap_first h122) h143 h131 (Seeds.swap_first h0))

theorem t959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h62 : W62 m) (h122 : W122 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL36 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit6 (r2666 m) h160 (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => Seeds.six47 (r3240 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)) h15 (Seeds.swap_first h29) (Seeds.swap_last h7) h143)

theorem t960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t952 ctx m h0 h7 h15 h46 h62 h80 h122 h143 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t958 ctx m h0 h7 h15 h46 h62 h80 h122 h143 h159)
    (fun h160 => t959 ctx m h0 h7 h15 h46 h62 h122 h143 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t961 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.six86 (r3608 m) (Seeds.swap_last h15) h29 (Seeds.swap_last h156) (Seeds.swap_last h122) (Seeds.swap_last h0) h7)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit107 (r2872 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last h0))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t961 ctx m h0 h7 h15 h29 h46 h63 h80 h122 h143)

theorem t963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t960 ctx m h0 h7 h15 h46 h62 h80 h122 h143)
    (fun h63 => t962 ctx m h0 h7 h15 h46 h63 h80 h122 h143)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.six26 (r2330 m) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h127)) h159 (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h80) h143)
    (fun h160 => ctx.cL24 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h46))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t965 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h80 : W80 m) (h122 : W122 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit6 (r2666 m) h160 (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => Seeds.five37 (r902 m) h122 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h80))

theorem t966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h80 : W80 m) (h122 : W122 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit61 (r2761 m) (Seeds.swap_last h122) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h143) h17)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.five2 (r3912 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h17) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => t965 ctx m h0 h7 h46 h80 h122 h129 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) h122 h46)
    (fun h127 => t964 ctx m h0 h46 h62 h80 h122 h127 h143)
    (fun h128 => Seeds.unit6 (r3398 m) h143 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t966 ctx m h0 h7 h17 h46 h80 h122 h129 h143)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL15 (r3032 m) (Seeds.swap_first h122) h143 h131 (Seeds.swap_first h0))

theorem t968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h122 : W122 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.five17 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h46) (Seeds.swap_last h96) (Seeds.swap_last h156))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL6 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h100) h63 h0)
    (fun h101 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))

theorem t969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t968 ctx m h0 h7 h17 h29 h46 h63 h80 h122 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.five37 (r902 m) h122 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h80))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL145 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_first h63) h17 (Seeds.swap_last h122))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t969 ctx m h0 h7 h17 h29 h46 h63 h80 h122 h143)

theorem t971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t967 ctx m h0 h7 h17 h46 h62 h80 h122 h143)
    (fun h63 => t970 ctx m h0 h7 h17 h46 h63 h80 h122 h143)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.five0 (r408 m) (Seeds.swap_last h0) h14 (Seeds.swap_last (Seeds.swap_first h122)) h143)
    (fun h15 => t963 ctx m h0 h7 h15 h46 h80 h122 h143)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t971 ctx m h0 h7 h17 h46 h80 h122 h143)

theorem t973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => t972 ctx m h0 h7 h46 h80 h122 h143)
    (fun h81 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem L247 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h122 : W122 m) (h143 : W143 m) : False :=
  t973 ctx m h0 h7 h46 h122 h143

theorem t974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL152 (r1112 m) h122 h138 h160 (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h63 : W63 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t974 ctx m h0 h7 h14 h29 h46 h63 h122 h138 h181)

theorem t976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => Seeds.unit72 (r676 m) h46 (Seeds.swap_last (Seeds.swap_first h181)) h138 h62 h14)
    (fun h63 => t975 ctx m h0 h7 h14 h46 h63 h122 h138 h181)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h63 : W63 m) (h122 : W122 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL145 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_first h63) h17 (Seeds.swap_last h122))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => ctx.cL140 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h17))

theorem t978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => Seeds.six39 (r2234 m) h7 (Seeds.swap_first h181) (Seeds.swap_first h17) (Seeds.swap_last h138) (Seeds.swap_first h46) (Seeds.swap_last h62))
    (fun h63 => t977 ctx m h0 h7 h17 h63 h122 h181)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t976 ctx m h0 h7 h14 h46 h122 h138 h181)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t978 ctx m h0 h7 h17 h46 h122 h138 h181)

theorem t980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h122 : W122 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => t979 ctx m h0 h7 h46 h122 h138 h181)
    (fun h139 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => L247 ctx m h0 h7 h46 h122 h143)

theorem L195 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h122 : W122 m) (h181 : W181 m) : False :=
  t980 ctx m h0 h7 h46 h122 h181

theorem t981 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h47 : W47 m) (h128 : W128 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five13 (r3782 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit82 (r4695 m) h82 (Seeds.swap_first h15) (Seeds.swap_last h7) h47 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h0))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L160 ctx, L179 ctx, L247 ctx, L195 ctx, t981 ctx⟩

end SevenDirections.Checked.B11
