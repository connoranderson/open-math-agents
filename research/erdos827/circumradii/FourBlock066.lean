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

/-! Conditional deductions for the seven-point chord proof, block 67. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B66

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  ct1336 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W42 m → W79 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL55 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → W130 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL30 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W79 m → W124 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL53 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W130 m → W140 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL292 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W127 m → W139 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL97 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W79 m → W129 m → W138 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  ct5226 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W62 m → W81 m → W122 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL382 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W122 m → False
  cL340 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W64 m → W120 m → False
  cL538 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W79 m → W185 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL504 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W79 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL551 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W101 m → W138 m → False
  cL371 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W124 m → W180 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL681 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W158 m → False
  cL680 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W156 m → False
  ct5302 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W66 m → W82 m → W141 m → False
  ct5304 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W45 m → W69 m → W82 m → W141 m → False

theorem t5227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.ct5226 m h0 h7 h14 h27 h47 h62 h81 h122)
    (fun h82 => ctx.cL298 m h0 h7 h14 h27 h47 h82)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t5228 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t5227 ctx m h0 h7 h14 h27 h47 h62 h122)
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L382 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h47 : W47 m) (h122 : W122 m) : False :=
  t5228 ctx m h0 h7 h14 h27 h47 h122

theorem t5229 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h64 : W64 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL258 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h130 h14 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL592 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_last h27) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h140 => ctx.cL311 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h14 (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5230 ctx m h0 h7 h14 h27 h35 h64 h79 h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL276 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h83 => Seeds.unit59 (r2383 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h27) (Seeds.swap_last h64) (Seeds.swap_last h35) h120)

theorem t5232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h64 : W64 m) (h120 : W120 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5229 ctx m h0 h7 h14 h27 h31 h64 h120)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL276 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h120 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h35 => t5231 ctx m h0 h7 h14 h27 h35 h64 h120)

theorem L340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h64 : W64 m) (h120 : W120 m) : False :=
  t5232 ctx m h0 h7 h14 h27 h64 h120

theorem t5233 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h79 : W79 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL347 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h120 (Seeds.swap_last h185) h7)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.six65 (r2174 m) h157 h14 h7 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h79) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h27))
    (fun h125 => Seeds.five40 (r996 m) (Seeds.swap_last (Seeds.swap_first h0)) h125 h27 (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t5234 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t5233 ctx m h0 h7 h14 h27 h31 h79 h157 h185)
    (fun h158 => Seeds.unit72 (r675 m) h27 (Seeds.swap_last h185) (Seeds.swap_last h158) (Seeds.swap_last h79) h31)
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t5235 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5234 ctx m h0 h7 h14 h27 h31 h79 h185)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL539 m h0 h7 h14 h27 h34 h79)
    (fun h35 => ctx.cL659 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h14 (Seeds.swap_last h185))

theorem L538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h79 : W79 m) (h185 : W185 m) : False :=
  t5235 ctx m h0 h7 h14 h27 h79 h185

theorem t5236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h79 : W79 m) : False :=
  branch7 m
    (fun h42 => ctx.ct1336 m h0 h7 h14 h28 h34 h42 h79)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t5237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h69 : W69 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5236 ctx m h0 h7 h14 h28 h34 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL573 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem L639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h69 : W69 m) : False :=
  t5237 ctx m h0 h7 h14 h28 h34 h69

theorem L504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h79 : W79 m) : False :=
  t5236 ctx m h0 h7 h14 h28 h34 h79

theorem t5238 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL243 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h97 (Seeds.swap_first h120) (Seeds.swap_first h140))
    (fun h98 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))
    (fun h99 => ctx.cL659 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL8 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t5239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL55 (r872 m) h120 h127 h139 (Seeds.swap_first h14) (Seeds.swap_last h35) (Seeds.swap_first h61))
    (fun h140 => t5238 ctx m h0 h7 h28 h35 h61 h69 h120 h127 h140)
    (fun h141 => ctx.cL87 (r872 m) h120 h127 (Seeds.swap_first h0) h141 (Seeds.swap_last h28) (Seeds.swap_last h35))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5240 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => ctx.cL312 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h69) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h82))
    (fun h97 => Seeds.unit111 (r2817 m) (Seeds.swap_last h65) (Seeds.swap_first h97) (Seeds.swap_last h82) (Seeds.swap_last h35) (Seeds.swap_first h120) (Seeds.swap_first h42))
    (fun h98 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL8 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t5241 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => t5240 ctx m h7 h28 h35 h42 h65 h69 h82 h120 h127)
    (fun h43 => ctx.cL331 (r872 m) h120 h127 (Seeds.swap_first h43) (Seeds.swap_last h69) (Seeds.swap_last h82))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit60 (r2786 m) h120 h46 h82)
    (fun h47 => ctx.cL592 (r998 m) h127 h120 (Seeds.swap_last h28) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t5242 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL49 m h0 h7 h14 h28 h79 h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t5241 ctx m h7 h14 h28 h35 h65 h69 h82 h120 h127)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t5243 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5239 ctx m h0 h7 h14 h28 h35 h61 h69 h120 h127)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t5242 ctx m h0 h7 h14 h28 h35 h65 h69 h120 h127)

theorem t5244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL45 m h0 h7 h14 h28 h33 h69)
    (fun h34 => L639 ctx m h0 h7 h14 h28 h34 h69)
    (fun h35 => t5243 ctx m h0 h7 h14 h28 h35 h69 h120 h127)

theorem t5245 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL49 m h0 h7 h14 h28 h79 h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL209 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h120))
    (fun h82 => ctx.cL51 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h82 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h83 => ctx.cL50 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h83 h28 (Seeds.swap_last (Seeds.swap_first h120)))

theorem t5246 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t5245 ctx m h0 h7 h14 h28 h61 h69 h120 h130)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit92 (r1383 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h65) (Seeds.swap_first h14) h130 (Seeds.swap_last h28))

theorem t5247 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t5244 ctx m h0 h7 h14 h28 h69 h120 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t5246 ctx m h0 h7 h14 h28 h69 h120 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) : False :=
  t5247 ctx m h0 h7 h14 h28 h69 h120

theorem t5248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL53 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h0) (Seeds.swap_first h7))
    (fun h181 => ctx.cL117 m h0 h7 h14 h33 h47 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => ctx.cL117 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h47)) h184)
    (fun h185 => Seeds.six11 (r504 m) (Seeds.swap_first h140) (Seeds.swap_first h185) h28 (Seeds.swap_last h14) (Seeds.swap_last h79) (Seeds.swap_first h47))

theorem t5249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.five13 (r1586 m) (Seeds.swap_first h126) (Seeds.swap_first h7) h140 h79 (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL297 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h33) (Seeds.swap_last h129) h7 h28)
    (fun h130 => t5248 ctx m h0 h7 h14 h28 h33 h47 h79 h130 h140 h159)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h79 : W79 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t5249 ctx m h0 h7 h14 h28 h33 h47 h79 h140 h159)
    (fun h160 => ctx.cL276 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h160) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t5251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h79 : W79 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL173 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) (Seeds.swap_first h28) h31 h140)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5250 ctx m h0 h7 h14 h28 h33 h47 h79 h140)
    (fun h34 => L504 ctx m h0 h7 h14 h28 h34 h79)
    (fun h35 => ctx.cL408 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h28) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h140)))

theorem t5252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h79 : W79 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r566 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h14) (Seeds.swap_first h28) (Seeds.swap_last h0) (Seeds.swap_last h42) (Seeds.swap_last h79))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => t5251 ctx m h0 h7 h14 h28 h47 h79 h140)

theorem L568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h79 : W79 m) (h140 : W140 m) : False :=
  t5252 ctx m h0 h7 h14 h28 h79 h140

theorem t5253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h63 : W63 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r353 m) (Seeds.swap_first h138) (Seeds.swap_last h31) (Seeds.swap_first h45) h66 h29)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r1688 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL296 (r26 m) (Seeds.swap_last h0) h31 h14 h45 h71 (Seeds.swap_last h138))

theorem t5254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL439 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h79 (Seeds.swap_first h29))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t5253 ctx m h0 h14 h29 h31 h45 h63 h101 h138)
    (fun h64 => ctx.cL687 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_first h45) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last h31))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5254 ctx m h0 h7 h14 h29 h31 h45 h79 h101 h138)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r890 m) h138 h45 h81)
    (fun h82 => ctx.cL597 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h31) (Seeds.swap_first h29))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL62 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h7 h29 (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL3 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_first h101) (Seeds.swap_last h129))
    (fun h130 => ctx.cL408 (r26 m) (Seeds.swap_last h0) h31 h46 h81 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t5256 ctx m h0 h7 h14 h29 h31 h46 h66 h81 h101 h138)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL8 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit6 (r1884 m) (Seeds.swap_last h81) (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL143 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h46 h71 h81)

theorem t5258 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL30 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h29) h0 (Seeds.swap_first h138))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5257 ctx m h0 h7 h14 h29 h31 h46 h81 h101 h138)
    (fun h82 => ctx.cL597 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h31) (Seeds.swap_first h29))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5259 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5255 ctx m h0 h7 h14 h29 h31 h45 h101 h138)
    (fun h46 => t5258 ctx m h0 h7 h14 h29 h31 h46 h101 h138)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h101 : W101 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL242 m h0 h7 h14 h33 h66 h101)
    (fun h67 => ctx.cL448 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h82) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL165 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) h33 (Seeds.swap_last h71))

theorem t5261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h101 : W101 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL597 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h101) (Seeds.swap_last h82))
    (fun h122 => t5260 ctx m h0 h7 h14 h29 h33 h43 h82 h101 h122 h138)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit60 (r675 m) h101 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t5262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h82 : W82 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL659 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => t5261 ctx m h0 h7 h14 h29 h33 h43 h82 h101 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL82 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) h101 h33)
    (fun h82 => t5262 ctx m h0 h7 h14 h29 h33 h43 h82 h101 h138)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t5264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t5263 ctx m h0 h7 h14 h29 h33 h43 h101 h138)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h46 => ctx.cL197 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h138) (Seeds.swap_first h101) h7)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t5259 ctx m h0 h7 h14 h29 h31 h101 h138)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t5264 ctx m h0 h7 h14 h29 h33 h101 h138)
    (fun h34 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit6 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem L551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h101 : W101 m) (h138 : W138 m) : False :=
  t5265 ctx m h0 h7 h14 h29 h101 h138

theorem t5266 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL438 (r126 m) h7 h0 (Seeds.swap_last h14) h61 (Seeds.swap_first h29) h180)
    (fun h62 => ctx.cK54 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h124)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h124 : W124 m) (h180 : W180 m) : False :=
  t5266 ctx m h0 h7 h14 h29 h124 h180

theorem t5267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r392 m) h79 h66 (Seeds.swap_first h181))
    (fun h67 => Seeds.unit98 (r377 m) (Seeds.swap_last h7) (Seeds.swap_first h63) (Seeds.swap_last h67) (Seeds.swap_first h29) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL448 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h69))
    (fun h70 => ctx.cL214 m h0 h7 h14 h29 h70 h181)
    (fun h71 => Seeds.unit61 (r2794 m) h181 (Seeds.swap_last h71) (Seeds.swap_first h63) h79 (Seeds.swap_first h14))

theorem t5268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h34 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t5269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t5267 ctx m h0 h7 h14 h29 h63 h79 h121 h129 h138 h181)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => ctx.cL387 (r1884 m) (Seeds.swap_last h181) (Seeds.swap_last h82) (Seeds.swap_first h138) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h83 => t5268 ctx m h0 h7 h14 h29 h63 h83 h121 h129 h138)

theorem t5270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cL29 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h83) h63 (Seeds.swap_first h130) (Seeds.swap_last h181))
    (fun h67 => ctx.cL141 (r1976 m) (Seeds.swap_last h130) (Seeds.swap_last h181) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h121) (Seeds.swap_first h0))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL448 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h69))
    (fun h70 => ctx.cL214 m h0 h7 h14 h29 h70 h181)
    (fun h71 => ctx.cL312 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h130) h71 (Seeds.swap_last h7))

theorem t5271 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL225 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h181) (Seeds.swap_first h79) h121 (Seeds.swap_first h7))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => ctx.cL387 (r1884 m) (Seeds.swap_last h181) (Seeds.swap_last h82) (Seeds.swap_first h138) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h83 => t5270 ctx m h0 h7 h14 h29 h63 h83 h121 h130 h138 h181)

theorem t5272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t5269 ctx m h0 h7 h14 h29 h63 h121 h129 h138 h181)
    (fun h130 => t5271 ctx m h0 h7 h14 h29 h63 h121 h130 h138 h181)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h121 : W121 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t5272 ctx m h0 h7 h14 h29 h63 h121 h138 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h122 : W122 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => ctx.cL29 (r902 m) h138 h122 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h181) (Seeds.swap_first h62))
    (fun h63 => ctx.cL260 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h122 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t5273 ctx m h0 h7 h14 h29 h121 h138 h181)
    (fun h122 => t5274 ctx m h0 h7 h14 h29 h122 h138 h181)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h138 : W138 m) (h181 : W181 m) : False :=
  t5275 ctx m h0 h7 h14 h29 h138 h181

theorem t5276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL342 (r26 m) (Seeds.swap_last h0) h31 h43 h158)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL296 (r26 m) (Seeds.swap_last h0) h31 h14 h45 h71 (Seeds.swap_last h138))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL158 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h138) (Seeds.swap_first h14) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t5277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h81 : W81 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL92 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) h81 h0 (Seeds.swap_first h29) h61)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => ctx.cL297 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h81) (Seeds.swap_last h139) h0 h63)
    (fun h64 => ctx.cL47 (r84 m) (Seeds.swap_last h42) h14 h31 (Seeds.swap_first h64) (Seeds.swap_last h139))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t5278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t5277 ctx m h0 h7 h14 h29 h31 h42 h71 h81 h97 h139)
    (fun h82 => ctx.cL123 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) (Seeds.swap_first h82) (Seeds.swap_last h97) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h83 => ctx.cL24 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h83) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h158)))

theorem t5279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit66 (r1623 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h28 => Seeds.six5 (r1160 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h28) (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h42) (Seeds.swap_last h158))
    (fun h29 => t5278 ctx m h0 h7 h14 h29 h31 h42 h71 h97 h139 h158)

theorem t5280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h47 : W47 m) (h71 : W71 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => ctx.cL30 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h14))
    (fun h28 => ctx.cL97 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h71) h14)
    (fun h29 => ctx.cK55 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h31))

theorem t5281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t5279 ctx m h0 h7 h14 h31 h42 h71 h97 h139 h158)
    (fun h43 => ctx.cL342 (r26 m) (Seeds.swap_last h0) h31 h43 h158)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t5280 ctx m h0 h7 h14 h31 h47 h71 h97 h139 h158)

theorem t5282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t5276 ctx m h0 h7 h14 h31 h71 h138 h158)
    (fun h139 => t5281 ctx m h0 h7 h14 h31 h71 h97 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL333 (r2 m) h0 h14 h71 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h71 : W71 m) (h101 : W101 m) (h126 : W126 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL331 (r126 m) h7 h0 h101 (Seeds.swap_first h126) h180)
    (fun h181 => Seeds.unit6 (r1112 m) h139 h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit6 (r926 m) (Seeds.swap_last h126) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h183 => ctx.cL3 (r920 m) (Seeds.swap_last h126) h139 (Seeds.swap_first h7) h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t5284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h101 : W101 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t5283 ctx m h0 h7 h71 h101 h126 h139 h158)
    (fun h127 => ctx.cL292 m h0 h7 h14 h31 h71 h127 h139)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL57 (r1286 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h130) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t5284 ctx m h0 h7 h14 h29 h31 h42 h71 h101 h139 h158)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL333 (r2 m) h0 h14 h71 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL47 (r62 m) h42 h26 h7 (Seeds.swap_first h71) (Seeds.swap_last h158))
    (fun h27 => Seeds.unit66 (r1623 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h28 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))
    (fun h29 => t5285 ctx m h0 h7 h14 h29 h31 h42 h71 h101 h158)

theorem t5287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h71 : W71 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL296 (r26 m) (Seeds.swap_last h0) h31 h14 h45 h71 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL333 (r2 m) h0 h14 h71 h141 h158)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t5286 ctx m h0 h7 h14 h31 h42 h71 h101 h158)
    (fun h43 => ctx.cL342 (r26 m) (Seeds.swap_last h0) h31 h43 h158)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t5287 ctx m h0 h7 h14 h31 h45 h71 h158)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t5289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t5282 ctx m h0 h7 h14 h31 h71 h97 h158)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL300 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 h99 (Seeds.swap_last h0) h14 h7)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => t5288 ctx m h0 h7 h14 h31 h71 h101 h158)

theorem L681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h158 : W158 m) : False :=
  t5289 ctx m h0 h7 h14 h31 h71 h158

theorem t5290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL225 (r1238 m) h140 (Seeds.swap_last h126) (Seeds.swap_last h156) (Seeds.swap_first h31) h124 (Seeds.swap_first h0))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h71 : W71 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six11 (r3626 m) h0 h61 (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h31))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL448 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h31) h126 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => L399 ctx (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) (Seeds.swap_first h126) h156)

theorem t5292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => L568 ctx (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h7 h125)
    (fun h70 => Seeds.unit61 (r694 m) (Seeds.swap_first h70) (Seeds.swap_last h31) h14 (Seeds.swap_last h126) (Seeds.swap_first h156))
    (fun h71 => t5291 ctx m h0 h7 h14 h26 h31 h71 h79 h125 h126 h156)

theorem t5293 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL439 (r170 m) (Seeds.swap_last h7) h79 h61 (Seeds.swap_last h14) h0 h46)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => ctx.cL232 (r170 m) (Seeds.swap_last h7) h79 h63 (Seeds.swap_last h14) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h64 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => L399 ctx (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) (Seeds.swap_first h126) h156)

theorem t5294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t5293 ctx m h0 h7 h14 h28 h46 h79 h125 h126 h156)
    (fun h47 => ctx.cL289 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_last h7) h156 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h126)))

theorem t5295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => t5292 ctx m h0 h7 h14 h26 h31 h79 h125 h126 h156)
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => t5294 ctx m h0 h7 h14 h28 h31 h79 h125 h126 h156)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t5296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t5290 ctx m h0 h7 h14 h31 h79 h124 h126 h156)
    (fun h125 => t5295 ctx m h0 h7 h14 h31 h79 h125 h126 h156)

theorem t5297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h99 => ctx.cL311 (r26 m) (Seeds.swap_last h0) h31 h14 h99 h79 h130)
    (fun h100 => ctx.cL312 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) (Seeds.swap_first h100) h31 h140)
    (fun h101 => ctx.cL312 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_first h101) h79 h130)

theorem t5298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h79 : W79 m) (h130 : W130 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL190 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141) (Seeds.swap_first h7))

theorem t5299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL179 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 (Seeds.swap_first h0) (Seeds.swap_first h79) (Seeds.swap_last h156))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t5297 ctx m h0 h7 h14 h31 h79 h130 h140)
    (fun h141 => t5298 ctx m h0 h7 h31 h79 h130 h141 h156)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t5300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => t5296 ctx m h0 h7 h14 h31 h79 h126 h156)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5299 ctx m h0 h7 h14 h31 h79 h130 h156)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h79 : W79 m) (h156 : W156 m) : False :=
  t5300 ctx m h0 h7 h14 h31 h79 h156

theorem t5301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.six49 (r3144 m) h31 h130 (Seeds.swap_first h183) (Seeds.swap_first h45) (Seeds.swap_first h0) (Seeds.swap_last h82))
    (fun h184 => ctx.cL124 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h7))
    (fun h185 => Seeds.six64 (r1520 m) h82 (Seeds.swap_last h14) (Seeds.swap_last h141) (Seeds.swap_first h185) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h66)))

theorem t5302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h66 : W66 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit82 (r4860 m) h0 (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_first h127) (Seeds.swap_first h31) (Seeds.swap_last h82))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t5301 ctx m h0 h7 h14 h31 h45 h66 h82 h130 h141)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5303 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL47 (r26 m) (Seeds.swap_last h0) h31 h26 h82 h126)
    (fun h127 => ctx.cL49 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h7 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.six11 (r126 m) h141 h130 h101 h7 (Seeds.swap_last h14) h82)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t5304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h69 : W69 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL103 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h99 => Seeds.unit74 (r4305 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h0))
    (fun h100 => Seeds.unit6 (r1764 m) (Seeds.swap_last h69) (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h101 => t5303 ctx m h0 h7 h14 h26 h31 h69 h82 h101 h141)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L382 ctx, L340 ctx, L538 ctx, L639 ctx, L504 ctx, L424 ctx, L568 ctx, L551 ctx, L371 ctx, L399 ctx, L681 ctx, L680 ctx, t5302 ctx, t5304 ctx⟩

end SevenDirections.Checked.B66
