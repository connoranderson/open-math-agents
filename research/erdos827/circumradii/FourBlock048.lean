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

/-! Conditional deductions for the seven-point chord proof, block 49. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B48

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL304 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W43 m → W83 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL31 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W126 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL201 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W123 m → W161 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL180 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W46 m → W138 m → False
  cL292 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W127 m → W139 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  ct3810 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W79 m → W98 m → W130 m → False
  ct3812 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W82 m → W98 m → W130 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL118 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W98 m → False
  cL217 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W80 m → W143 m → False
  cL23 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W64 m → W131 m → False
  cL39 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W131 m → W141 m → False
  cL40 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W131 m → False
  cL224 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W80 m → False
  cL110 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W129 m → W139 m → False
  cL269 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W42 m → W161 m → False
  cL38 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W65 m → W161 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  ct3886 : ∀ m : Model G, W7 m → W16 m → W26 m → W32 m → W42 m → W65 m → False
  ct3889 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W45 m → W65 m → W120 m → W141 m → False

theorem t3813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.ct3810 m h0 h7 h14 h33 h47 h69 h79 h98 h130)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL128 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69) h81)
    (fun h82 => ctx.ct3812 m h0 h7 h14 h33 h47 h69 h82 h98 h130)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h98 : W98 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r866 m) h126 h33 h69)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t3813 ctx m h0 h7 h14 h33 h47 h69 h98 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h98 : W98 m) : False :=
  t3814 ctx m h0 h7 h14 h33 h47 h69 h98

theorem t3815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => ctx.cL32 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last h35) h122 h80 h181)
    (fun h182 => ctx.cL15 (r1136 m) (Seeds.swap_last h122) (Seeds.swap_last h158) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h183 => Seeds.six11 (r390 m) (Seeds.swap_first h183) (Seeds.swap_last h143) h35 h62 (Seeds.swap_last h80) h101)
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.six87 (r200 m) (Seeds.swap_first h122) h0 (Seeds.swap_first h15) (Seeds.swap_last h7) (Seeds.swap_first h101) (Seeds.swap_first h158) (Seeds.swap_last h42) (Seeds.swap_last h32) h80)
    (fun h33 => ctx.cL160 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_first h25) (Seeds.swap_last h122) h7 (Seeds.swap_first h143))
    (fun h34 => ctx.cL304 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) h101 (Seeds.swap_last h7) h42 h34)
    (fun h35 => t3815 ctx m h0 h7 h15 h25 h35 h62 h80 h101 h122 h143 h158)

theorem t3817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.six52 (r246 m) h159 h101 (Seeds.swap_last h80) h143 h25 (Seeds.swap_last h32) (Seeds.swap_last h62))
    (fun h33 => ctx.cL160 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_first h25) (Seeds.swap_last h122) h7 (Seeds.swap_first h143))
    (fun h34 => ctx.cL304 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) h101 (Seeds.swap_last h7) h42 h34)
    (fun h35 => ctx.cL141 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_last (Seeds.swap_first h35)) h25 (Seeds.swap_first h143) (Seeds.swap_first h159))

theorem t3818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h80 : W80 m) (h101 : W101 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r254 m) h25 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => t3816 ctx m h0 h7 h15 h25 h42 h62 h80 h101 h122 h143 h158)
    (fun h159 => t3817 ctx m h0 h7 h15 h25 h42 h62 h80 h101 h122 h143 h159)
    (fun h160 => ctx.cL12 (r24 m) (Seeds.swap_last h0) h25 h42 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL309 (r420 m) h97 (Seeds.swap_last h25) h42 (Seeds.swap_last h7) h15 h143)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL219 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_last h80) (Seeds.swap_first h99) (Seeds.swap_first h15) (Seeds.swap_first h122))
    (fun h100 => ctx.cL68 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last h143) h42 (Seeds.swap_first h100))
    (fun h101 => t3818 ctx m h0 h7 h15 h25 h42 h62 h80 h101 h122 h143)

theorem t3820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t3819 ctx m h0 h7 h15 h25 h42 h62 h80 h122 h143)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t3821 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h25 : W25 m) (h42 : W42 m) (h71 : W71 m) (h80 : W80 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.six52 (r998 m) (Seeds.swap_last h71) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h80) h127 (Seeds.swap_last (Seeds.swap_first h0)) h158)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h80 : W80 m) (h127 : W127 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r872 m) (Seeds.swap_first h66) (Seeds.swap_last h15) (Seeds.swap_first h25) (Seeds.swap_first h42) (Seeds.swap_first h0) h127)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit6 (r986 m) h127 h15 (Seeds.swap_first h69))
    (fun h70 => ctx.cL180 (r168 m) (Seeds.swap_last h7) h62 h80 h0 (Seeds.swap_first h15) h70 h181)
    (fun h71 => t3821 ctx m h0 h25 h42 h71 h80 h127 h158)

theorem t3823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t3822 ctx m h0 h7 h15 h25 h42 h62 h80 h127 h158 h181)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.five13 (r3134 m) (Seeds.swap_first h64) (Seeds.swap_last h143) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h127))
    (fun h65 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)

theorem t3824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => t3823 ctx m h0 h7 h15 h25 h42 h80 h123 h127 h143 h158 h181)
    (fun h182 => Seeds.five6 (r1046 m) h158 (Seeds.swap_last h127) (Seeds.swap_first h25) (Seeds.swap_first h7) (Seeds.swap_first h182))
    (fun h183 => ctx.cL20 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127))
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r254 m) h25 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL94 (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) h157 (Seeds.swap_last h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h158 => t3824 ctx m h0 h7 h15 h25 h42 h80 h123 h127 h143 h158)
    (fun h159 => Seeds.unit59 (r1070 m) (Seeds.swap_last h80) h127 h143 (Seeds.swap_last (Seeds.swap_first h0)) h159)
    (fun h160 => ctx.cL12 (r24 m) (Seeds.swap_last h0) h25 h42 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h80 : W80 m) (h130 : W130 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL309 (r420 m) h97 (Seeds.swap_last h25) h42 (Seeds.swap_last h7) h15 h143)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit100 (r1188 m) (Seeds.swap_first h25) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) h15 (Seeds.swap_first h99))
    (fun h100 => ctx.cL68 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last h143) h42 (Seeds.swap_first h100))
    (fun h101 => Seeds.six10 (r390 m) (Seeds.swap_first h181) h42 (Seeds.swap_first h15) h62 h101 (Seeds.swap_last h130) (Seeds.swap_last h7) (Seeds.swap_last h143) (Seeds.swap_last h80))

theorem t3827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h130 : W130 m) (h143 : W143 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t3826 ctx m h0 h7 h15 h25 h42 h62 h80 h130 h143 h181)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.six42 (r3248 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h143) (Seeds.swap_last h130) (Seeds.swap_last h0) (Seeds.swap_first h65) (Seeds.swap_first h15) (Seeds.swap_last h7))

theorem t3828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h69 : W69 m) (h101 : W101 m) (h123 : W123 m) (h130 : W130 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.five0 (r174 m) (Seeds.swap_last h25) (Seeds.swap_last h32) (Seeds.swap_last h123) (Seeds.swap_last h130))
    (fun h33 => ctx.cL235 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h33) (Seeds.swap_last h15) (Seeds.swap_first h25))
    (fun h34 => Seeds.five7 (r1592 m) h123 h130 (Seeds.swap_first h25) (Seeds.swap_last h34) (Seeds.swap_first h42))
    (fun h35 => ctx.cL8 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))

theorem t3829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h101 : W101 m) (h123 : W123 m) (h130 : W130 m) (h143 : W143 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.five13 (r1704 m) h123 (Seeds.swap_first h66) h183 h80 (Seeds.swap_last h101))
    (fun h67 => Seeds.five2 (r4080 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => t3828 ctx m h0 h15 h25 h42 h69 h101 h123 h130 h143 h158)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL247 (r246 m) h25 (Seeds.swap_last h0) h71 (Seeds.swap_first h123) (Seeds.swap_last h130))

theorem t3830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h130 : W130 m) (h143 : W143 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL309 (r420 m) h97 (Seeds.swap_last h25) h42 (Seeds.swap_last h7) h15 h143)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => ctx.cL68 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last h143) h42 (Seeds.swap_first h100))
    (fun h101 => t3829 ctx m h0 h15 h25 h42 h80 h101 h123 h130 h143 h158 h183)

theorem t3831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h130 : W130 m) (h143 : W143 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r254 m) h25 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL211 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h130))
    (fun h158 => t3830 ctx m h0 h7 h15 h25 h42 h80 h123 h130 h143 h158 h183)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => ctx.cL12 (r24 m) (Seeds.swap_last h0) h25 h42 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => t3827 ctx m h0 h7 h15 h25 h42 h80 h123 h130 h143 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => t3831 ctx m h0 h7 h15 h25 h42 h80 h123 h130 h143 h183)
    (fun h184 => Seeds.unit60 (r1322 m) h25 h80 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t3825 ctx m h0 h7 h15 h25 h42 h80 h123 h127 h143)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => t3832 ctx m h0 h7 h15 h25 h42 h80 h123 h130 h143)
    (fun h131 => ctx.cL20 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t3834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL12 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h120)) h25)
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => t3820 ctx m h0 h7 h15 h25 h42 h80 h122 h143)
    (fun h123 => t3833 ctx m h0 h7 h15 h25 h42 h80 h123 h143)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L217 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h42 : W42 m) (h80 : W80 m) (h143 : W143 m) : False :=
  t3834 ctx m h0 h7 h15 h25 h42 h80 h143

theorem t3835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h80 : W80 m) (h123 : W123 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit73 (r532 m) h80 h64 (Seeds.swap_last h0) (Seeds.swap_first h131) (Seeds.swap_last h139) (Seeds.swap_first h123))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.five24 (r1494 m) (Seeds.swap_last (Seeds.swap_first h7)) h141 (Seeds.swap_last h131) (Seeds.swap_last h32) (Seeds.swap_first h159))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.five6 (r1800 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 (Seeds.swap_last h143) (Seeds.swap_last h131) (Seeds.swap_last h25))

theorem t3836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => t3835 ctx m h0 h7 h15 h25 h32 h46 h64 h80 h123 h131 h159)
    (fun h81 => ctx.cL20 (r1212 m) h46 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL274 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_first h64) h15 h83 h131)

theorem t3837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h123 : W123 m) (h131 : W131 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => t3836 ctx m h0 h7 h15 h25 h32 h46 h64 h97 h123 h131 h159)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL219 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_last h32) h99 h15 (Seeds.swap_first h123))
    (fun h100 => ctx.cL15 (r2210 m) (Seeds.swap_last (Seeds.swap_first h25)) h100 h46 (Seeds.swap_last h7))
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t3838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h123 : W123 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t3837 ctx m h0 h7 h15 h25 h32 h46 h64 h123 h131 h159 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL37 (r722 m) (Seeds.swap_first h0) h15 h7 h32 h46 (Seeds.swap_first h185))

theorem t3839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => ctx.cL180 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h15 h46 h156)
    (fun h157 => ctx.cL249 (r24 m) (Seeds.swap_last h0) h25 h32 h15 h46 h131 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t3838 ctx m h0 h7 h15 h25 h32 h46 h64 h123 h131 h159)
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => ctx.cL274 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h131) h25 (Seeds.swap_first h161) h64)

theorem t3840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h131 : W131 m) : False :=
  branch20 m
    (fun h120 => ctx.cL12 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h120)) h25)
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL21 m h0 h7 h15 h25 h46 h122)
    (fun h123 => t3839 ctx m h0 h7 h15 h25 h32 h46 h64 h123 h131)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h64 : W64 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t3840 ctx m h0 h7 h15 h25 h32 h46 h64 h131)
    (fun h33 => ctx.cL210 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h46 h33 h25)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L23 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h64 : W64 m) (h131 : W131 m) : False :=
  t3841 ctx m h0 h7 h15 h25 h46 h64 h131

theorem t3842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h131 : W131 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL180 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h15 h46 h156)
    (fun h157 => ctx.cL249 (r24 m) (Seeds.swap_last h0) h25 h32 h15 h46 h131 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.five0 (r1766 m) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h160 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h161 => ctx.cL213 (r4116 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h7))

theorem t3843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h131 : W131 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t3842 ctx m h0 h7 h15 h25 h32 h46 h131 h141)
    (fun h33 => ctx.cL210 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h46 h33 h25)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L39 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h46 : W46 m) (h131 : W131 m) (h141 : W141 m) : False :=
  t3843 ctx m h0 h7 h15 h25 h46 h131 h141

theorem t3844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.five21 (r3324 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h131) (Seeds.swap_last h0))
    (fun h81 => Seeds.unit58 (r2268 m) (Seeds.swap_last h26) h46 (Seeds.swap_first h81) (Seeds.swap_last h32) h15)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL270 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 (Seeds.swap_last h83) h46 (Seeds.swap_first h99))

theorem t3845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.six7 (r272 m) (Seeds.swap_first h46) (Seeds.swap_first h120) (Seeds.swap_first h15) (Seeds.swap_last h0) (Seeds.swap_last h7) h66 h80)
    (fun h67 => Seeds.unit100 (r2992 m) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => ctx.cL304 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_first h161) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.five13 (r374 m) h26 (Seeds.swap_last h80) (Seeds.swap_first h65) (Seeds.swap_first h70) (Seeds.swap_first h180))
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t3846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h80 : W80 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL236 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h32) h15 h131)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL140 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_first h131) h26 (Seeds.swap_first h63))
    (fun h64 => ctx.cL292 (r1850 m) (Seeds.swap_last h64) h180 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h161))
    (fun h65 => t3845 ctx m h0 h7 h15 h26 h32 h46 h65 h80 h100 h120 h131 h139 h161 h180)

theorem t3847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t3846 ctx m h0 h7 h15 h26 h32 h46 h80 h100 h120 h131 h139 h161 h180)
    (fun h81 => Seeds.unit58 (r2268 m) (Seeds.swap_last h26) h46 (Seeds.swap_first h81) (Seeds.swap_last h32) h15)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL93 (r2696 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t3847 ctx m h0 h7 h15 h26 h32 h46 h100 h120 h131 h139 h161 h180)
    (fun h181 => Seeds.five37 (r318 m) (Seeds.swap_last h32) (Seeds.swap_last h26) (Seeds.swap_first h15) (Seeds.swap_first h46) h181)
    (fun h182 => Seeds.five6 (r1112 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h26) (Seeds.swap_first h32) (Seeds.swap_last h182))
    (fun h183 => Seeds.five17 (r480 m) h32 h0 (Seeds.swap_first h131) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t3849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h100 : W100 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => t3848 ctx m h0 h7 h15 h26 h32 h46 h100 h120 h131 h139 h161)
    (fun h121 => Seeds.unit60 (r2066 m) h121 h46 h100)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t3850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL136 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_first h46) h131)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t3844 ctx m h0 h7 h15 h26 h32 h46 h99 h131 h139)
    (fun h100 => t3849 ctx m h0 h7 h15 h26 h32 h46 h100 h131 h139 h161)
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t3851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL42 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last h156) (Seeds.swap_first h131) h26)
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL3 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t3850 ctx m h0 h7 h15 h26 h32 h46 h131 h139 h161)

theorem t3852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t3851 ctx m h0 h7 h15 h26 h32 h46 h131 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem L40 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h131 : W131 m) : False :=
  t3852 ctx m h0 h7 h15 h26 h32 h46 h131

theorem t3853 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => ctx.cL152 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h64))
    (fun h185 => Seeds.unit61 (r659 m) (Seeds.swap_first h15) h80 (Seeds.swap_last h7) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t3854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h130 => t3853 ctx m h7 h15 h33 h47 h64 h80 h130 h139)
    (fun h131 => ctx.cL143 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h139) h0 (Seeds.swap_last h131))

theorem t3855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL98 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h31) (Seeds.swap_first h64) h26)
    (fun h32 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => t3854 ctx m h0 h7 h15 h33 h47 h64 h80 h139)
    (fun h34 => ctx.cL70 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last h139) h26 (Seeds.swap_first h80))
    (fun h35 => ctx.cL14 (r24 m) (Seeds.swap_last h0) h26 h35 h47)

theorem t3856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t3855 ctx m h0 h7 h15 h26 h47 h64 h80 h139)
    (fun h140 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => Seeds.five2 (r2964 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem L224 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) : False :=
  t3856 ctx m h0 h7 h15 h26 h47 h64 h80

theorem t3857 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.six86 (r3008 m) (Seeds.swap_last h7) (Seeds.swap_last h35) h96 (Seeds.swap_last h68) (Seeds.swap_last (Seeds.swap_first h0)) h15)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit92 (r4218 m) (Seeds.swap_first h35) h0 h26 (Seeds.swap_last h129) (Seeds.swap_last h15) (Seeds.swap_first h101))

theorem t3858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => t3857 ctx m h0 h7 h15 h26 h35 h68 h129 h139)

theorem L110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  t3858 ctx m h0 h7 h15 h26 h68 h129 h139

theorem t3859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h42 : W42 m) (h61 : W61 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL234 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h27) (Seeds.swap_first h32))
    (fun h140 => Seeds.unit100 (r3712 m) (Seeds.swap_last h99) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h61))
    (fun h141 => Seeds.five7 (r3086 m) h161 (Seeds.swap_first h141) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h42 : W42 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3859 ctx m h0 h7 h15 h27 h32 h42 h61 h99 h161)
    (fun h62 => Seeds.unit60 (r2040 m) h62 h32 h161)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.five37 (r3966 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h42) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t3861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h42 : W42 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r974 m) h27 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => ctx.cK63 (r488 m) h32 (Seeds.swap_last h42) (Seeds.swap_last h97) h27 (Seeds.swap_first h161))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => t3860 ctx m h0 h7 h15 h27 h32 h42 h99 h161)
    (fun h100 => ctx.cL20 (r782 m) (Seeds.swap_first h42) h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem L269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h42 : W42 m) (h161 : W161 m) : False :=
  t3861 ctx m h0 h7 h15 h27 h32 h42 h161

theorem t3862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL68 m h0 h7 h28 h65 h120 h161)
    (fun h121 => Seeds.six5 (r972 m) h65 h121 h43 (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL201 m h0 h7 h28 h80 h123 h161)
    (fun h124 => ctx.cL247 (r852 m) h15 (Seeds.swap_first h0) h124 h69 (Seeds.swap_last h65))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t3862 ctx m h0 h7 h15 h28 h43 h65 h69 h80 h139 h161)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => L39 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h65 h82)
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h67 => ctx.cL20 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_first h15))
    (fun h68 => ctx.cL21 (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h68)
    (fun h69 => t3863 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h139 h161)
    (fun h70 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h71 => ctx.cL20 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t3865 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.five21 (r2646 m) h35 (Seeds.swap_last h0) h65 (Seeds.swap_first h80) (Seeds.swap_last h139))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => ctx.cL6 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32 h15)
    (fun h33 => t3864 ctx m h0 h7 h15 h28 h33 h43 h65 h139 h161)
    (fun h34 => L40 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h34 h28 h43 h65)
    (fun h35 => t3865 ctx m h0 h7 h15 h28 h35 h43 h65 h139)

theorem t3867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL114 (r320 m) (Seeds.swap_last h67) h98 h65 (Seeds.swap_last h0) (Seeds.swap_first h28) (Seeds.swap_first h15))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five24 (r1638 m) (Seeds.swap_last (Seeds.swap_first h15)) h82 (Seeds.swap_last h65) (Seeds.swap_last h28) (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t3868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h67 => t3867 ctx m h0 h15 h28 h43 h65 h67 h82 h161)
    (fun h68 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL16 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15) (Seeds.swap_last h43))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.five24 (r3060 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h15) h71)

theorem t3869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => ctx.cL6 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32 h15)
    (fun h33 => L39 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h65 h82)
    (fun h34 => L40 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h34 h28 h43 h65)
    (fun h35 => t3868 ctx m h0 h15 h28 h35 h43 h65 h82 h140 h161)

theorem t3870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h83 : W83 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h130 => L23 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h130 h65)
    (fun h131 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t3871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h83 : W83 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => ctx.cL6 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32 h15)
    (fun h33 => t3870 ctx m h0 h7 h15 h33 h43 h65 h83 h140)
    (fun h34 => L40 ctx (r722 m) (Seeds.swap_first h0) h15 h7 h34 h28 h43 h65)
    (fun h35 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t3869 ctx m h0 h7 h15 h28 h43 h65 h82 h140 h161)
    (fun h83 => t3871 ctx m h0 h7 h15 h28 h43 h65 h83 h140 h161)

theorem t3873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t3866 ctx m h0 h7 h15 h28 h43 h65 h139 h161)
    (fun h140 => t3872 ctx m h0 h7 h15 h28 h43 h65 h140 h161)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem L38 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h161 : W161 m) : False :=
  t3873 ctx m h0 h7 h15 h28 h43 h65 h161

theorem t3874 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.five36 (r504 m) (Seeds.swap_last h66) (Seeds.swap_last h43) h63 (Seeds.swap_last h139) h121)
    (fun h140 => Seeds.unit6 (r2678 m) h131 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL211 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h7 h142 h131 (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h143 => ctx.cL16 (r2312 m) (Seeds.swap_first h121) h131 h143 (Seeds.swap_first h7))

theorem t3875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => Seeds.six7 (r1934 m) (Seeds.swap_first h121) (Seeds.swap_last h42) h0 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h66)) h63)
    (fun h43 => t3874 ctx m h7 h15 h28 h43 h63 h66 h121 h131)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit83 (r2043 m) h121 h46 (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) h0 (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h47 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t3876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) : False :=
  branch16 m
    (fun h96 => ctx.cL152 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h7 (Seeds.swap_last h34) (Seeds.swap_first h96))
    (fun h97 => ctx.cL3 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_first h34))
    (fun h98 => ctx.cL11 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_last h15) (Seeds.swap_first h28))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL15 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h63))
    (fun h101 => ctx.cL213 (r1478 m) (Seeds.swap_first h66) h63 h0 (Seeds.swap_first h121) (Seeds.swap_first h101) (Seeds.swap_first h28))

theorem t3877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL282 (r1478 m) (Seeds.swap_first h66) h63 (Seeds.swap_first h15) (Seeds.swap_first h121) (Seeds.swap_last h31) (Seeds.swap_first h28))
    (fun h32 => t3875 ctx m h0 h7 h15 h28 h32 h63 h66 h121 h131)
    (fun h33 => ctx.cL12 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) h33)
    (fun h34 => t3876 ctx m h0 h7 h15 h28 h34 h63 h66 h121)
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t3878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.five21 (r1094 m) h28 h31 h15 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h180))
    (fun h181 => Seeds.unit6 (r392 m) h79 h66 (Seeds.swap_first h181))
    (fun h182 => ctx.cL126 (r126 m) h7 h0 (Seeds.swap_first h65) h121 (Seeds.swap_last h131) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)

theorem t3879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3878 ctx m h0 h7 h15 h28 h31 h65 h66 h79 h121 h131)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL64 (r494 m) h44 (Seeds.swap_last h31) h15 (Seeds.swap_first h82) h28 (Seeds.swap_first h65))
    (fun h83 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t3880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => Seeds.six11 (r1520 m) (Seeds.swap_last h31) (Seeds.swap_last h42) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) h0)
    (fun h43 => ctx.cL31 (r26 m) (Seeds.swap_last h0) h31 h15 h43 h131 h121)
    (fun h44 => t3879 ctx m h0 h7 h15 h28 h31 h44 h65 h66 h121 h131)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit83 (r2043 m) h121 h46 (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) h0 (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h47 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t3881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h121 : W121 m) (h131 : W131 m) (h159 : W159 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL258 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit6 (r2678 m) h131 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => Seeds.five24 (r1494 m) (Seeds.swap_last (Seeds.swap_first h7)) h141 (Seeds.swap_last h131) (Seeds.swap_last h32) (Seeds.swap_first h159))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL16 (r2312 m) (Seeds.swap_first h121) h131 h143 (Seeds.swap_first h7))

theorem t3882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h121 : W121 m) (h131 : W131 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL300 (r3992 m) (Seeds.swap_first h131) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h121) (Seeds.swap_last h65))
    (fun h159 => t3881 ctx m h0 h7 h15 h32 h121 h131 h159 h180)
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => Seeds.five2 (r768 m) h28 (Seeds.swap_first h0) h32 h161)

theorem t3883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => t3882 ctx m h0 h7 h15 h28 h32 h65 h121 h131 h180)
    (fun h181 => ctx.cL238 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) h131 h32 (Seeds.swap_first h181) (Seeds.swap_first h66))
    (fun h182 => ctx.cL126 (r126 m) h7 h0 (Seeds.swap_first h65) h121 (Seeds.swap_last h131) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => ctx.cL270 (r126 m) h7 h0 (Seeds.swap_first h15) (Seeds.swap_first h65) h121 h185)

theorem t3884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3880 ctx m h0 h7 h15 h28 h31 h65 h66 h121 h131)
    (fun h32 => t3883 ctx m h0 h7 h15 h28 h32 h65 h66 h121 h131)
    (fun h33 => ctx.cL12 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) h33)
    (fun h34 => ctx.cL251 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last h34) (Seeds.swap_last h65))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t3885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t3877 ctx m h0 h7 h15 h28 h63 h66 h121 h131)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t3884 ctx m h0 h7 h15 h28 h65 h66 h121 h131)

theorem L188 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h66 : W66 m) (h121 : W121 m) (h131 : W131 m) : False :=
  t3885 ctx m h0 h7 h15 h28 h66 h121 h131

theorem t3886 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h65 : W65 m) : False :=
  branch26 m
    (fun h156 => ctx.cL219 (r62 m) h42 h26 h7 h16 (Seeds.swap_first h65) h156)
    (fun h157 => ctx.cL20 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => ctx.cL219 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) h16 h161)

theorem t3887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL103 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_first h66) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h67 => ctx.cL119 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h26) h120)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five37 (r72 m) h32 h26 h69 (Seeds.swap_first h100) h141)
    (fun h70 => ctx.cL147 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last h100) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => t3887 ctx m h0 h7 h16 h26 h32 h65 h100 h120 h141 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.five6 (r3008 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)) h32)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t3889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => ctx.cL29 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h45) (Seeds.swap_last h96) (Seeds.swap_first h0) h26)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t3888 ctx m h0 h7 h16 h26 h32 h45 h65 h100 h120 h141)
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L118 ctx, L217 ctx, L23 ctx, L39 ctx, L40 ctx, L224 ctx, L110 ctx, L269 ctx, L38 ctx, L188 ctx, t3886 ctx, t3889 ctx⟩

end SevenDirections.Checked.B48
