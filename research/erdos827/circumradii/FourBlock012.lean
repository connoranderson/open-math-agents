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
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40

/-! Conditional deductions for the seven-point chord proof, block 13. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B12

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  ct981 : ∀ m : Model G, W0 m → W7 m → W15 m → W47 m → W128 m → W141 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL48 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W183 m → False
  ct1053 : ∀ m : Model G, W0 m → W8 m → W13 m → W44 m → W70 m → W81 m → W138 m → False
  ct1061 : ∀ m : Model G, W0 m → W8 m → W13 m → W44 m → W61 m → W70 m → W83 m → W123 m → W138 m → False

theorem t982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h128 : W128 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => ctx.ct981 m h0 h7 h15 h47 h128 h141)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L163 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h47 : W47 m) (h128 : W128 m) (h141 : W141 m) : False :=
  t982 ctx m h0 h7 h47 h128 h141

theorem t983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.five20 (r2210 m) (Seeds.swap_first h96) (Seeds.swap_first h157) (Seeds.swap_first h180) (Seeds.swap_last h79) h15)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => Seeds.six62 (r132 m) (Seeds.swap_last h180) (Seeds.swap_last h157) h0 (Seeds.swap_first h100) h79 h142)
    (fun h101 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))

theorem t984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => t983 ctx m h0 h7 h15 h26 h68 h79 h121 h128 h142 h157 h180)
    (fun h181 => ctx.cL15 (r1256 m) (Seeds.swap_last h128) (Seeds.swap_last h157) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL12 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) h68 (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t985 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six42 (r2174 m) (Seeds.swap_last h68) (Seeds.swap_last h183) (Seeds.swap_first h83) h15 (Seeds.swap_first h31) (Seeds.swap_first h142) (Seeds.swap_last h128))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.five21 (r1154 m) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h15) h83 (Seeds.swap_last (Seeds.swap_first h63)))

theorem t986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL15 (r1256 m) (Seeds.swap_last h128) (Seeds.swap_last h157) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => t985 ctx m h0 h15 h63 h68 h83 h128 h142 h157 h183)
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL145 (r1850 m) (Seeds.swap_last h64) h180 (Seeds.swap_last h83) (Seeds.swap_first h128) (Seeds.swap_first h96))
    (fun h181 => ctx.cL15 (r1256 m) (Seeds.swap_last h128) (Seeds.swap_last h157) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t987 ctx m h0 h7 h33 h64 h68 h83 h96 h121 h128 h142 h157)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.six42 (r1634 m) (Seeds.swap_first h0) h64 h26 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h96) (Seeds.swap_first h68))

theorem t989 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h181 => ctx.cL15 (r1256 m) (Seeds.swap_last h128) (Seeds.swap_last h157) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.five13 (r134 m) h7 h68 h64 (Seeds.swap_first h100) (Seeds.swap_first h183))
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h64 : W64 m) (h68 : W68 m) (h100 : W100 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six86 (r2958 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h128) h68 (Seeds.swap_last h31))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t989 ctx m h7 h15 h33 h64 h68 h100 h121 h128 h142 h157)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => t988 ctx m h0 h7 h15 h26 h64 h68 h83 h96 h121 h128 h142 h157)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => t990 ctx m h0 h7 h15 h64 h68 h100 h121 h128 h142 h157)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t986 ctx m h0 h15 h63 h68 h83 h121 h128 h142 h157)
    (fun h64 => t991 ctx m h0 h7 h15 h26 h64 h68 h83 h121 h128 h142 h157)
    (fun h65 => ctx.cL12 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h68) (Seeds.swap_first h65))

theorem t993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t984 ctx m h0 h7 h15 h26 h44 h68 h79 h121 h128 h142 h157)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2789 m) h157 h15 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t992 ctx m h0 h7 h15 h26 h44 h68 h83 h121 h128 h142 h157)

theorem t994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h44 : W44 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h64 => ctx.cL119 (r126 m) h7 h0 h64 h44 (Seeds.swap_first h159))
    (fun h65 => Seeds.five35 (r2168 m) (Seeds.swap_first h33) h65 (Seeds.swap_last h128) (Seeds.swap_first h181) (Seeds.swap_first h142))

theorem t995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t994 ctx m h0 h7 h15 h33 h44 h121 h128 h142 h159 h181)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit66 (r721 m) h159 h79 h68 (Seeds.swap_last h35))

theorem t996 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h128 : W128 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.six28 (r2642 m) (Seeds.swap_last h15) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h83) h35 (Seeds.swap_last h26))

theorem t997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t996 ctx m h0 h15 h26 h63 h83 h128 h159)
    (fun h64 => ctx.cL119 (r126 m) h7 h0 h64 h44 (Seeds.swap_first h159))
    (fun h65 => ctx.cL12 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h68) (Seeds.swap_first h65))

theorem t998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t995 ctx m h0 h7 h15 h26 h44 h68 h79 h121 h128 h142 h159 h181)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t997 ctx m h0 h7 h15 h26 h44 h68 h83 h121 h128 h159)

theorem t999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r1956 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h180) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h26))
    (fun h181 => t998 ctx m h0 h7 h15 h26 h44 h68 h121 h128 h142 h159 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t1000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t993 ctx m h0 h7 h15 h26 h44 h68 h121 h128 h142 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => t999 ctx m h0 h7 h15 h26 h44 h68 h121 h128 h142 h159)
    (fun h160 => ctx.cL20 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 h142)
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t1001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h79 : W79 m) (h121 : W121 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.six41 (r1974 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h28) h79 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h159) (Seeds.swap_first h7))

theorem t1002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL15 (r494 m) h44 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h142))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t1001 ctx m h0 h7 h15 h28 h33 h79 h121 h159)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.five37 (r926 m) h128 (Seeds.swap_first h0) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h79))

theorem t1003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.six62 (r1032 m) (Seeds.swap_first h63) (Seeds.swap_first h83) (Seeds.swap_last h128) h7 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit66 (r1879 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) h121)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t1004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t1003 ctx m h0 h7 h15 h28 h63 h68 h83 h121 h128 h159)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL12 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h68) (Seeds.swap_first h65))

theorem t1005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1002 ctx m h0 h7 h15 h28 h44 h79 h121 h128 h142 h159)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t1004 ctx m h0 h7 h15 h28 h44 h68 h83 h121 h128 h159)

theorem t1006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h63 : W63 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => ctx.cL115 (r3656 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h100) (Seeds.swap_last h79) (Seeds.swap_first h63) (Seeds.swap_last h0))
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t1007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1006 ctx m h0 h15 h28 h31 h63 h68 h79 h121 h128)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit73 (r1762 m) h63 h79 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h44))

theorem t1008 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six28 (r2234 m) h15 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.six42 (r2666 m) (Seeds.swap_last (Seeds.swap_first h68)) h65 (Seeds.swap_last h79) (Seeds.swap_last h15) (Seeds.swap_last h35) h7 (Seeds.swap_last (Seeds.swap_first h0)))

theorem t1009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.five13 (r3866 m) (Seeds.swap_first h142) (Seeds.swap_first h68) (Seeds.swap_last h181) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => Seeds.six86 (r2958 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h128) h68 (Seeds.swap_last h31))
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t1010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1009 ctx m h0 h15 h28 h31 h65 h68 h79 h121 h128 h142 h181)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.five35 (r2168 m) (Seeds.swap_first h33) h65 (Seeds.swap_last h128) (Seeds.swap_first h181) (Seeds.swap_first h142))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.six42 (r2666 m) (Seeds.swap_last (Seeds.swap_first h68)) h65 (Seeds.swap_last h79) (Seeds.swap_last h15) (Seeds.swap_last h35) h7 (Seeds.swap_last (Seeds.swap_first h0)))

theorem t1011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t1008 ctx m h0 h7 h15 h65 h68 h79 h128 h161 h180)
    (fun h181 => t1010 ctx m h0 h7 h15 h28 h65 h68 h79 h121 h128 h142 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL12 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) h68 (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t1012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t1007 ctx m h0 h15 h28 h44 h63 h68 h79 h121 h128)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1011 ctx m h0 h7 h15 h28 h44 h65 h68 h79 h121 h128 h142 h161)

theorem t1013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) : False :=
  branch16 m
    (fun h96 => Seeds.six62 (r1032 m) (Seeds.swap_first h63) (Seeds.swap_first h83) (Seeds.swap_last h128) h7 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))
    (fun h101 => Seeds.five0 (r1224 m) (Seeds.swap_first h0) h28 (Seeds.swap_first h68) (Seeds.swap_first h101))

theorem t1014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t1013 ctx m h0 h7 h15 h28 h44 h63 h68 h83 h121 h128)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL12 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h68) (Seeds.swap_first h65))

theorem t1015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1012 ctx m h0 h7 h15 h28 h44 h68 h79 h121 h128 h142 h161)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t1014 ctx m h0 h7 h15 h28 h44 h68 h83 h121 h128)

theorem t1016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => t1005 ctx m h0 h7 h15 h28 h44 h68 h121 h128 h142 h159)
    (fun h160 => ctx.cL20 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 h142)
    (fun h161 => t1015 ctx m h0 h7 h15 h28 h44 h68 h121 h128 h142 h161)

theorem t1017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.five0 (r12 m) h68 (Seeds.swap_last h97) h128 (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => ctx.cL140 (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h100 => Seeds.six86 (r2958 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h128) h68 (Seeds.swap_last h31))
    (fun h101 => Seeds.five7 (r3968 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h0) h29 (Seeds.swap_first h121))

theorem t1018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h64 : W64 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h181 => ctx.cL119 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_first h128) (Seeds.swap_last h181) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t1019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h64 => t1018 ctx m h0 h7 h15 h29 h33 h44 h64 h121 h128 h142)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1017 ctx m h0 h15 h29 h31 h68 h121 h128 h142 h157)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t1019 ctx m h0 h7 h15 h29 h33 h44 h121 h128 h142)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t1021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h79 : W79 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six28 (r2234 m) h15 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t1022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) (h79 : W79 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t1021 ctx m h0 h15 h29 h44 h79 h128 h161 h180)
    (fun h181 => ctx.cL119 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_first h128) (Seeds.swap_last h181) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL12 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) h68 (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t1023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t1018 ctx m h0 h7 h15 h29 h33 h44 h64 h121 h128 h142)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t1024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h64 : W64 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1022 ctx m h0 h15 h29 h44 h68 h79 h121 h128 h142 h161)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t1023 ctx m h0 h7 h15 h29 h44 h64 h83 h121 h128 h142)

theorem t1025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.five36 (r1448 m) (Seeds.swap_first h15) h63 h128 (Seeds.swap_first h29) h161)
    (fun h64 => t1024 ctx m h0 h7 h15 h29 h44 h64 h68 h121 h128 h142 h161)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t1020 ctx m h0 h7 h15 h29 h44 h68 h121 h128 h142 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 h142)
    (fun h161 => t1025 ctx m h0 h7 h15 h29 h44 h68 h121 h128 h142 h161)

theorem t1027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t1000 ctx m h0 h7 h15 h26 h44 h68 h121 h128 h142)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t1016 ctx m h0 h7 h15 h28 h44 h68 h121 h128 h142)
    (fun h29 => t1026 ctx m h0 h7 h15 h29 h44 h68 h121 h128 h142)

theorem t1028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h45 : W45 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => ctx.cL24 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h45))
    (fun h160 => ctx.cL20 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 h142)
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t1029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h45 : W45 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t1028 ctx m h0 h26 h45 h68 h121 h128 h142)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => ctx.cL247 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h121 h45 (Seeds.swap_last (Seeds.swap_first h29)))

theorem t1030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t1027 ctx m h0 h7 h15 h44 h68 h121 h128 h142)
    (fun h45 => t1029 ctx m h0 h7 h15 h45 h68 h121 h128 h142)
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t1031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h64 : W64 m) (h69 : W69 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL160 (r126 m) h7 h0 h69 h128 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL20 (r992 m) h121 (Seeds.swap_last h128) (Seeds.swap_last h185))

theorem t1032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h69 : W69 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t1031 ctx m h0 h7 h64 h69 h121 h128 h142)
    (fun h65 => ctx.cL160 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_first h128) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t1033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t1030 ctx m h0 h7 h15 h68 h121 h128 h142)
    (fun h69 => t1032 ctx m h0 h7 h69 h121 h128 h142)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t1034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t1033 ctx m h0 h7 h15 h121 h128 h142)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L210 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h121 : W121 m) (h128 : W128 m) (h142 : W142 m) : False :=
  t1034 ctx m h0 h7 h121 h128 h142

theorem L48 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h71 : W71 m) (h183 : W183 m) : False :=
  Seeds.unit59 (r115 m) (Seeds.swap_last (Seeds.swap_first h183)) h0 (Seeds.swap_first h71) h8 h34

theorem t1035 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1736 m) (Seeds.swap_first h138) (Seeds.swap_first h13) (Seeds.swap_first h156) (Seeds.swap_first h31))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit61 (r664 m) (Seeds.swap_first h81) (Seeds.swap_last h44) h8 h138 (Seeds.swap_first h158))
    (fun h159 => Seeds.five3 (r770 m) h13 h31 (Seeds.swap_first h159) (Seeds.swap_first h81))
    (fun h160 => Seeds.unit6 (r324 m) (Seeds.swap_last h31) (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))

theorem t1036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h27 : W27 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit60 (r3549 m) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h124 => t1035 ctx m h0 h8 h13 h31 h44 h70 h81 h97 h124 h138)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h27 : W27 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t1036 ctx m h0 h8 h13 h27 h31 h44 h70 h81 h97 h138)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r3674 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h100) h27)
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1038 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h81 : W81 m) (h97 : W97 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r1736 m) (Seeds.swap_first h138) (Seeds.swap_first h13) (Seeds.swap_first h156) (Seeds.swap_first h31))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit61 (r664 m) (Seeds.swap_first h81) (Seeds.swap_last h44) h8 h138 (Seeds.swap_first h158))
    (fun h159 => Seeds.five3 (r770 m) h13 h31 (Seeds.swap_first h159) (Seeds.swap_first h81))
    (fun h160 => Seeds.unit6 (r324 m) (Seeds.swap_last h31) (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h161 => Seeds.six25 (r2214 m) h97 (Seeds.swap_last h44) (Seeds.swap_first h31) (Seeds.swap_last h161) h29 (Seeds.swap_last h8))

theorem t1039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit59 (r938 m) h100 h138 h44 h121 (Seeds.swap_first h13))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit60 (r3549 m) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h124 => Seeds.unit59 (r588 m) (Seeds.swap_last h124) h44 h29 (Seeds.swap_last h13) (Seeds.swap_first h100))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t1038 ctx m h0 h8 h13 h29 h31 h44 h81 h97 h138)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => t1039 ctx m h0 h8 h13 h29 h31 h44 h100 h138)
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h31 : W31 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t1037 ctx m h0 h8 h13 h27 h31 h44 h70 h81 h138)
    (fun h28 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h29 => t1040 ctx m h0 h8 h13 h29 h31 h44 h70 h81 h138)

theorem t1042 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit61 (r664 m) (Seeds.swap_first h81) (Seeds.swap_last h44) h8 h138 (Seeds.swap_first h158))
    (fun h159 => Seeds.five40 (r84 m) h13 h33 h0 (Seeds.swap_first h81) (Seeds.swap_first h159))
    (fun h160 => Seeds.five13 (r4046 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => Seeds.unit66 (r997 m) (Seeds.swap_first h44) (Seeds.swap_first h61) h183 (Seeds.swap_first h161))

theorem t1043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h81 : W81 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t1042 ctx m h0 h8 h13 h33 h44 h61 h70 h81 h97 h138 h183)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => Seeds.six35 (r74 m) h61 h33 (Seeds.swap_last h138) (Seeds.swap_first h131) h44 (Seeds.swap_first h100) (Seeds.swap_first h70))
    (fun h101 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t1044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit61 (r664 m) (Seeds.swap_first h81) (Seeds.swap_last h44) h8 h138 (Seeds.swap_first h158))
    (fun h159 => Seeds.five40 (r84 m) h13 h33 h0 (Seeds.swap_first h81) (Seeds.swap_first h159))
    (fun h160 => Seeds.five13 (r4046 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => ctx.cL20 (r3992 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h124))

theorem t1045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.six35 (r1946 m) h63 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h44) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h138)) h121 (Seeds.swap_first h0))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t1044 ctx m h0 h8 h13 h29 h33 h44 h63 h70 h81 h124 h131 h138)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t1046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit98 (r1288 m) (Seeds.swap_last h138) h13 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h44) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h61 => t1043 ctx m h0 h8 h13 h33 h44 h61 h70 h81 h131 h138 h183)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t1045 ctx m h0 h8 h13 h29 h33 h44 h63 h70 h81 h131 h138)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t1047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r617 m) h33 h138 (Seeds.swap_first h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t1046 ctx m h0 h8 h13 h29 h33 h44 h70 h81 h131 h138 h183)
    (fun h184 => Seeds.five13 (r2720 m) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r2103 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h29 => t1047 ctx m h0 h8 h13 h29 h33 h44 h70 h81 h131 h138)

theorem t1049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL20 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h129) h13)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t1048 ctx m h0 h8 h13 h33 h44 h70 h81 h131 h138)

theorem t1050 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h27 : W27 m) (h70 : W70 m) (h81 : W81 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r623 m) h27 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.five18 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_first h138) (Seeds.swap_first h183) h127)
    (fun h184 => Seeds.five35 (r2556 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h70)) h13)
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h27 : W27 m) (h35 : W35 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t1050 ctx m h0 h8 h13 h27 h70 h81 h127 h138)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cK55 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last h129) h0 (Seeds.swap_first h35))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r2652 m) h35 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t1051 ctx m h0 h8 h13 h27 h35 h70 h81 h138)
    (fun h28 => Seeds.unit66 (r2481 m) (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h29 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t1053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h70 : W70 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1041 ctx m h0 h8 h13 h31 h44 h70 h81 h138)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t1049 ctx m h0 h8 h13 h33 h44 h70 h81 h138)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t1052 ctx m h0 h8 h13 h35 h44 h70 h81 h138)

theorem t1054 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit61 (r2790 m) (Seeds.swap_last h70) (Seeds.swap_first h61) (Seeds.swap_first h180) (Seeds.swap_last h83) h8)
    (fun h181 => ctx.cL243 (r1736 m) (Seeds.swap_last h123) h181 (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.five18 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_first h138) (Seeds.swap_first h183) h127)
    (fun h184 => Seeds.five2 (r2952 m) h83 (Seeds.swap_first h8) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1055 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit83 (r3503 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h70) h83 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h44) (Seeds.swap_first h138))
    (fun h159 => Seeds.five40 (r1956 m) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h131)) h70 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit60 (r2042 m) h61 h44 h160)
    (fun h161 => Seeds.unit66 (r997 m) (Seeds.swap_first h44) (Seeds.swap_first h61) h183 (Seeds.swap_first h161))

theorem t1056 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit61 (r2790 m) (Seeds.swap_last h70) (Seeds.swap_first h61) (Seeds.swap_first h180) (Seeds.swap_last h83) h8)
    (fun h181 => ctx.cL20 (r1970 m) (Seeds.swap_last h70) (Seeds.swap_last h181) (Seeds.swap_last h97))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => t1055 ctx m h8 h13 h28 h44 h61 h70 h83 h123 h131 h138 h183)
    (fun h184 => Seeds.five2 (r2952 m) h83 (Seeds.swap_first h8) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit66 (r1251 m) h8 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h70)) h13)

theorem t1057 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h13 : W13 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t1056 ctx m h8 h13 h28 h44 h61 h70 h83 h97 h123 h131 h138)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL243 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last h99) (Seeds.swap_last h28))
    (fun h100 => Seeds.six35 (r74 m) h61 h33 (Seeds.swap_last h138) (Seeds.swap_first h131) h44 (Seeds.swap_first h100) (Seeds.swap_first h70))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1058 (_ctx : Inputs G) (m : Model G) (h8 : W8 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.six64 (r296 m) h97 h29 (Seeds.swap_last h44) h83 (Seeds.swap_last h8) (Seeds.swap_last h61))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six35 (r74 m) h61 h33 (Seeds.swap_last h138) (Seeds.swap_first h131) h44 (Seeds.swap_first h100) (Seeds.swap_first h70))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.six37 (r2 m) h70 h8 h61 h27 h13 h0 (Seeds.swap_first h83))
    (fun h28 => t1057 ctx m h8 h13 h28 h33 h44 h61 h70 h83 h123 h131 h138)
    (fun h29 => t1058 ctx m h8 h29 h33 h44 h61 h70 h83 h131 h138)

theorem t1060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3549 m) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t1059 ctx m h0 h8 h13 h33 h44 h61 h70 h83 h123 h131 h138)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h44 : W44 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t1054 ctx m h8 h13 h44 h61 h70 h83 h123 h127 h138)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => t1060 ctx m h0 h8 h13 h44 h61 h70 h83 h123 h131 h138)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L163 ctx, L210 ctx, L48 ctx, t1053 ctx, t1061 ctx⟩

end SevenDirections.Checked.B12
