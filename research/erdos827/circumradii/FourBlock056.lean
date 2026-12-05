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
import FourLabels42
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 57. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B56

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL262 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W100 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL27 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W79 m → W161 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL31 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W126 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL227 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W141 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL30 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W79 m → W124 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL33 : ∀ m : Model G, W0 m → W7 m → W32 m → W125 m → W140 m → W180 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL76 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W69 m → W121 m → False
  cL26 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W126 m → W185 m → False
  cL23 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W64 m → W131 m → False
  cL39 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W131 m → W141 m → False
  cL110 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W129 m → W139 m → False
  cL38 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W65 m → W161 m → False
  cL264 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W65 m → W120 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL176 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W98 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL153 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W66 m → W82 m → W96 m → False
  cL156 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W65 m → W66 m → False
  cL79 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W66 m → W127 m → W180 m → False
  cL250 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W80 m → W124 m → W143 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  ct4423 : ∀ m : Model G, W0 m → W7 m → W26 m → W33 m → W42 m → W66 m → W98 m → W130 m → W141 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL106 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W130 m → W141 m → False
  cL239 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W81 m → W98 m → W140 m → False
  cL58 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W66 m → W96 m → W129 m → False
  cL109 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W47 m → W66 m → W100 m → False
  cL174 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W66 m → W139 m → False
  cL100 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W101 m → W143 m → W157 m → W180 m → False
  cL108 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W65 m → W80 m → W141 m → False
  ct4496 : ∀ m : Model G, W0 m → W7 m → W21 m → W28 m → W39 m → W42 m → W49 m → W65 m → W75 m → W123 m → False

theorem t4424 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h100 : W100 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r1754 m) (Seeds.swap_last h180) h82 h100)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit59 (r820 m) h183 (Seeds.swap_last (Seeds.swap_first h42)) h141 h33 h7)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.five40 (r1974 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h185) h82 (Seeds.swap_first h0) (Seeds.swap_last h157))

theorem t4425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h100 : W100 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL177 (r438 m) (Seeds.swap_last h79) h42 (Seeds.swap_first h100) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h130))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => t4424 ctx m h0 h7 h33 h42 h66 h82 h100 h130 h141 h157)
    (fun h83 => Seeds.unit92 (r1433 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h7) (Seeds.swap_first h141) (Seeds.swap_last h33))

theorem t4426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h100 : W100 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t4425 ctx m h0 h7 h14 h33 h42 h66 h100 h130 h141 h157)
    (fun h158 => Seeds.six74 (r1682 m) h158 (Seeds.swap_last h42) (Seeds.swap_first h7) (Seeds.swap_first h66) (Seeds.swap_last h130) (Seeds.swap_last h26) h141)
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t4427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.ct4423 m h0 h7 h26 h33 h42 h66 h98 h130 h141)
    (fun h99 => Seeds.unit52 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) h42 (Seeds.swap_first h33))
    (fun h100 => t4426 ctx m h0 h7 h14 h26 h33 h42 h66 h100 h130 h141)
    (fun h101 => ctx.cL242 m h0 h7 h14 h33 h66 h101)

theorem t4428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h82 : W82 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.five32 (r198 m) (Seeds.swap_last h14) h82 (Seeds.swap_last h26) (Seeds.swap_first h120) (Seeds.swap_last h157))
    (fun h121 => ctx.cL175 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 (Seeds.swap_last h63) h130 (Seeds.swap_first h26) (Seeds.swap_last h33))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL66 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) (Seeds.swap_last h82) h141)

theorem t4429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL51 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h64) h33 (Seeds.swap_first h157))
    (fun h99 => Seeds.unit52 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) h42 (Seeds.swap_first h33))
    (fun h100 => Seeds.unit73 (r3004 m) (Seeds.swap_first h157) (Seeds.swap_last h100) (Seeds.swap_first h64) (Seeds.swap_first h0) h130 h67)
    (fun h101 => ctx.cL80 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h141))

theorem t4430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h82 : W82 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t4428 ctx m h0 h7 h14 h26 h33 h63 h82 h130 h141 h157)
    (fun h64 => t4429 ctx m h0 h7 h26 h33 h42 h64 h67 h130 h141 h157)
    (fun h65 => ctx.cL187 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 h130 h67 h65)

theorem t4431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h82 : W82 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t4430 ctx m h0 h7 h14 h26 h33 h42 h67 h82 h130 h141 h157)
    (fun h158 => ctx.cL241 (r1260 m) h158 (Seeds.swap_last h33) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => ctx.cL121 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t4432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six26 (r1806 m) (Seeds.swap_first h79) h141 (Seeds.swap_last (Seeds.swap_first h7)) h67 (Seeds.swap_first h33) h42)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => t4431 ctx m h0 h7 h14 h26 h33 h42 h67 h82 h130 h141)
    (fun h83 => ctx.cL68 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67 (Seeds.swap_first h83))

theorem t4433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => t4427 ctx m h0 h7 h14 h26 h33 h42 h66 h130 h141)
    (fun h67 => t4432 ctx m h0 h7 h14 h26 h33 h42 h67 h130 h141)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five37 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit72 (r2050 m) (Seeds.swap_last h71) (Seeds.swap_last h42) (Seeds.swap_first h33) (Seeds.swap_first h7) (Seeds.swap_last h130))

theorem L106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h130 : W130 m) (h141 : W141 m) : False :=
  t4433 ctx m h0 h7 h14 h26 h33 h42 h130 h141

theorem t4434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h121 => Seeds.six52 (r2450 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h0) (Seeds.swap_first h33) h42 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h121) (Seeds.swap_first h67))
    (fun h122 => ctx.cL219 m h0 h7 h14 h33 h81 h122)
    (fun h123 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h124 => ctx.cL206 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h140) (Seeds.swap_first h7))
    (fun h125 => ctx.cL16 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_last h184) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t4435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h129 : W129 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five3 (r1922 m) (Seeds.swap_first h140) (Seeds.swap_first h184) h61 (Seeds.swap_last h42))
    (fun h62 => ctx.cL264 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h33) (Seeds.swap_last h62) (Seeds.swap_last h0) h81 h184)
    (fun h63 => t4434 ctx m h0 h7 h14 h33 h42 h63 h67 h81 h129 h140 h184)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL80 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h129) (Seeds.swap_last h33) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t4436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t4435 ctx m h0 h7 h14 h33 h42 h67 h81 h98 h129 h140 h184)
    (fun h130 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t4437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h81 : W81 m) (h98 : W98 m) (h140 : W140 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL241 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h81 h0 (Seeds.swap_first h33) (Seeds.swap_last h42) (Seeds.swap_first h140))
    (fun h67 => t4436 ctx m h0 h7 h14 h33 h42 h67 h81 h98 h140 h184)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL36 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_first h81) (Seeds.swap_first h69))
    (fun h70 => Seeds.six5 m h140 h42 h70 h98 h14 h7)
    (fun h71 => Seeds.six14 (r3924 m) h0 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h140) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t4438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h81 : W81 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.five21 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h140) h7)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => t4437 ctx m h0 h7 h14 h33 h42 h81 h98 h140 h184)
    (fun h185 => Seeds.six66 (r3726 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h81) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h14) h7)

theorem L239 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h42 : W42 m) (h81 : W81 m) (h98 : W98 m) (h140 : W140 m) : False :=
  t4438 ctx m h0 h7 h14 h33 h42 h81 h98 h140

theorem t4439 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h120 : W120 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL237 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL262 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h83) (Seeds.swap_last h96) h65 h28)

theorem t4440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1331 m) h43 h66 (Seeds.swap_first h181))
    (fun h182 => t4439 ctx m h7 h14 h28 h33 h43 h65 h66 h96 h120 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => Seeds.unit80 (r1127 m) h129 (Seeds.swap_first h14) h185 (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_last h28))

theorem t4441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch20 m
    (fun h120 => t4440 ctx m h0 h7 h14 h28 h33 h43 h65 h66 h96 h120 h129)
    (fun h121 => Seeds.unit100 (r3230 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h43) h129)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => ctx.cL306 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h129 (Seeds.swap_last h14) (Seeds.swap_first h33))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.six4 (r2600 m) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h66))
    (fun h64 => ctx.cL87 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h43 h33)
    (fun h65 => t4441 ctx m h0 h7 h14 h28 h33 h43 h65 h66 h96 h129)

theorem t4443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h62 : W62 m) (h66 : W66 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1331 m) h43 h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => ctx.cL94 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h62) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r1112 m) h122 (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h185 => ctx.cL103 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t4444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h62 : W62 m) (h66 : W66 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => ctx.cL20 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 h43)
    (fun h160 => t4443 ctx m h0 h7 h29 h33 h43 h62 h66 h96 h122 h129 h140 h160)
    (fun h161 => Seeds.six63 (r168 m) (Seeds.swap_last h14) h161 h129 h62 (Seeds.swap_last h7) (Seeds.swap_first h29) h43)

theorem t4445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h62 : W62 m) (h66 : W66 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r824 m) (Seeds.swap_last h29) h66 (Seeds.swap_last h122) h138 h96)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => t4444 ctx m h0 h7 h14 h29 h33 h43 h62 h66 h96 h122 h129 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t4446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h62 : W62 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => t4445 ctx m h0 h7 h14 h29 h33 h43 h62 h66 h96 h122 h129)
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t4447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t4446 ctx m h0 h7 h14 h29 h33 h43 h62 h66 h96 h129)
    (fun h63 => Seeds.six4 (r2600 m) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h66))
    (fun h64 => ctx.cL87 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h43 h33)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => t4442 ctx m h0 h7 h14 h28 h33 h43 h66 h96 h129)
    (fun h29 => t4447 ctx m h0 h7 h14 h29 h33 h43 h66 h96 h129)

theorem L58 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h96 : W96 m) (h129 : W129 m) : False :=
  t4448 ctx m h0 h7 h14 h33 h43 h66 h96 h129

theorem t4449 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit72 (r3592 m) h180 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h66)) h47 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h181 => ctx.cL76 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h7))
    (fun h182 => Seeds.six70 (r1982 m) (Seeds.swap_last (Seeds.swap_first h66)) h182 (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h124))
    (fun h183 => ctx.cL62 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h183) h47 h32)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))

theorem t4450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit59 (r599 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h32) (Seeds.swap_first h28) (Seeds.swap_last h66) (Seeds.swap_first h47))
    (fun h121 => Seeds.unit66 (r13 m) (Seeds.swap_first h100) h121 h139 (Seeds.swap_first h47))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.six33 (r3678 m) (Seeds.swap_first h100) (Seeds.swap_last h7) (Seeds.swap_first h47) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h124 => t4449 ctx m h7 h15 h28 h32 h47 h65 h66 h80 h100 h124)
    (fun h125 => ctx.cL114 (r722 m) (Seeds.swap_first h0) h15 h32 h28 (Seeds.swap_last (Seeds.swap_first h47)) h125)

theorem t4451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL93 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h61 h47 h28 h32)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.six19 (r1044 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h28) (Seeds.swap_last h139) h131 h7)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => t4450 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h80 h100 h131 h139)

theorem t4452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h82 : W82 m) (h100 : W100 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit59 (r599 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h32) (Seeds.swap_first h28) (Seeds.swap_last h66) (Seeds.swap_first h47))
    (fun h121 => Seeds.unit66 (r13 m) (Seeds.swap_first h100) h121 h139 (Seeds.swap_first h47))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit60 (r1346 m) h123 h82 h100)
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => ctx.cL114 (r722 m) (Seeds.swap_first h0) h15 h32 h28 (Seeds.swap_last (Seeds.swap_first h47)) h125)

theorem t4453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h82 : W82 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r1754 m) (Seeds.swap_last h180) h82 h100)
    (fun h181 => t4452 ctx m h0 h15 h28 h32 h47 h66 h82 h100 h139 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL62 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h183) h47 h32)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))

theorem t4454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t4451 ctx m h0 h7 h15 h28 h32 h47 h66 h80 h100 h131 h139)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t4453 ctx m h0 h7 h15 h28 h32 h47 h66 h82 h100 h139)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL93 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h127 (Seeds.swap_last (Seeds.swap_first h47)) h32 h28)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.six49 (r1860 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h129) (Seeds.swap_last h100) (Seeds.swap_first h139))
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => t4454 ctx m h0 h7 h15 h28 h32 h47 h66 h100 h131 h139)

theorem t4456 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) (h129 : W129 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.six26 (r3078 m) (Seeds.swap_last h158) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h32))
    (fun h183 => ctx.cL62 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h183) h47 h32)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))

theorem t4457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL93 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h127 (Seeds.swap_last (Seeds.swap_first h47)) h32 h28)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t4456 ctx m h7 h15 h28 h32 h47 h66 h100 h129 h141 h158)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit66 (r273 m) h47 (Seeds.swap_last h131) (Seeds.swap_first h121) (Seeds.swap_first h28))

theorem t4458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t4457 ctx m h0 h7 h15 h28 h32 h47 h66 h100 h121 h141 h158)
    (fun h159 => ctx.cL157 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h141 h121 (Seeds.swap_first h159) (Seeds.swap_first h100))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL6 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32 h15)

theorem t4459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit59 (r599 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h32) (Seeds.swap_first h28) (Seeds.swap_last h66) (Seeds.swap_first h47))
    (fun h121 => t4458 ctx m h0 h7 h15 h28 h32 h47 h66 h100 h121 h141)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL227 m h0 h7 h28 h66 h123 h141)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL114 (r722 m) (Seeds.swap_first h0) h15 h32 h28 (Seeds.swap_last (Seeds.swap_first h47)) h125)

theorem t4460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t4455 ctx m h0 h7 h15 h28 h32 h47 h66 h100 h139)
    (fun h140 => ctx.cL278 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h100) (Seeds.swap_last h66) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h140)) h28)
    (fun h141 => t4459 ctx m h0 h7 h15 h28 h32 h47 h66 h100 h141)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem L109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h66 : W66 m) (h100 : W100 m) : False :=
  t4460 ctx m h0 h7 h15 h28 h32 h47 h66 h100

theorem t4461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL150 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h47 (Seeds.swap_first h28) (Seeds.swap_first h16) h0)
    (fun h80 => L106 ctx (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h100) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_first h32) (Seeds.swap_first h65) (Seeds.swap_first h28))
    (fun h81 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL6 (r2528 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82) (Seeds.swap_first h139))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit100 (r2395 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h96)) h65 h16)
    (fun h97 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h98 => ctx.cL176 m h0 h7 h16 h28 h47 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t4461 ctx m h0 h7 h16 h28 h32 h47 h65 h66 h100 h139)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL150 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h47 (Seeds.swap_first h28) (Seeds.swap_first h16) h0)
    (fun h80 => ctx.cL121 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h65))
    (fun h81 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL153 m h0 h7 h16 h28 h66 h82 h96)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t4464 (_ctx : Inputs G) (m : Model G) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h100 : W100 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.six25 (r2670 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h47)) h100 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h159 => Seeds.six25 (r1014 m) h159 (Seeds.swap_last h100) h33 (Seeds.swap_last h47) (Seeds.swap_last h28) (Seeds.swap_last h65))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t4465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => t4463 ctx m h0 h7 h16 h28 h47 h65 h66 h96 h139)
    (fun h97 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h98 => ctx.cL176 m h0 h7 h16 h28 h47 h65 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t4464 ctx m h16 h28 h33 h47 h65 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL156 m h0 h7 h16 h31 h47 h65 h66)
    (fun h32 => t4462 ctx m h0 h7 h16 h28 h32 h47 h65 h66 h139)
    (fun h33 => t4465 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h139)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L174 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h139 : W139 m) : False :=
  t4466 ctx m h0 h7 h16 h28 h47 h65 h66 h139

theorem t4467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL51 (r62 m) h42 h26 h7 h31 h15 h101 (Seeds.swap_last h157))
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => ctx.cL154 (r3432 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h180) h42 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL12 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h34))
    (fun h35 => ctx.cL143 (r2666 m) (Seeds.swap_last h35) h157 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h15) (Seeds.swap_last h79))

theorem t4468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h35 : W35 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL177 (r24 m) (Seeds.swap_last h0) h26 h35 h66 h157 (Seeds.swap_first h180))
    (fun h67 => ctx.cL11 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h67) (Seeds.swap_last h0) (Seeds.swap_first h79))
    (fun h68 => Seeds.six52 (r3864 m) (Seeds.swap_first h7) (Seeds.swap_last h79) (Seeds.swap_first h101) h26 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit72 (r2061 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h26) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h180))

theorem t4469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL143 (r1922 m) h17 h79 (Seeds.swap_last h180) (Seeds.swap_last h31) (Seeds.swap_last h157))
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => ctx.cL154 (r3432 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h180) h42 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL12 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h34))
    (fun h35 => t4468 ctx m h0 h7 h17 h26 h35 h79 h101 h143 h157 h180)

theorem t4470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r432 m) (Seeds.swap_last h79) h14 h143)
    (fun h15 => t4467 ctx m h0 h7 h15 h26 h42 h79 h101 h157 h180)
    (fun h16 => Seeds.six52 (r3416 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h42) (Seeds.swap_first h26) (Seeds.swap_first h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h17 => t4469 ctx m h0 h7 h17 h26 h42 h79 h101 h143 h157 h180)

theorem t4471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h101 : W101 m) (h130 : W130 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1388 m) (Seeds.swap_first h143) (Seeds.swap_last h15) h46 (Seeds.swap_last h79) (Seeds.swap_first h66))
    (fun h67 => ctx.cL11 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h67) (Seeds.swap_last h0) (Seeds.swap_first h79))
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit72 (r2061 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h26) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h180))

theorem t4472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h46 : W46 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h127 => ctx.cL250 (r3392 m) h143 (Seeds.swap_last (Seeds.swap_first h157)) h180 (Seeds.swap_last h101) (Seeds.swap_first h26) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h128 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => t4471 ctx m h0 h7 h15 h26 h46 h79 h101 h130 h143 h180)
    (fun h131 => Seeds.six33 (r252 m) (Seeds.swap_last h26) h131 (Seeds.swap_last h0) (Seeds.swap_first h143) (Seeds.swap_last h79) h157 h31)

theorem t4473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4472 ctx m h0 h7 h15 h26 h31 h46 h79 h101 h143 h157 h180)
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => ctx.cL12 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h34))
    (fun h35 => ctx.cL143 (r2666 m) (Seeds.swap_last h35) h157 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h15) (Seeds.swap_last h79))

theorem t4474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h66 : W66 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h127 => ctx.cL270 (r3392 m) h143 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h46)) h180 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.five37 (r3768 m) (Seeds.swap_first h131) (Seeds.swap_first h143) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h180)) h26)

theorem t4475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => t4474 ctx m h0 h7 h17 h26 h46 h66 h143 h157 h180)
    (fun h67 => ctx.cL11 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h67) (Seeds.swap_last h0) (Seeds.swap_first h79))
    (fun h68 => Seeds.six52 (r3864 m) (Seeds.swap_first h7) (Seeds.swap_last h79) (Seeds.swap_first h101) h26 (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit72 (r2061 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h26) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h180))

theorem t4476 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r432 m) (Seeds.swap_last h79) h14 h143)
    (fun h15 => t4473 ctx m h0 h7 h15 h26 h46 h79 h101 h143 h157 h180)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t4475 ctx m h0 h7 h17 h26 h46 h79 h101 h143 h157 h180)

theorem t4477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => t4470 ctx m h0 h7 h26 h42 h79 h101 h143 h157 h180)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL12 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h143) (Seeds.swap_last h7))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => t4476 ctx m h0 h7 h26 h46 h79 h101 h143 h157 h180)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem L100 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) (h157 : W157 m) (h180 : W180 m) : False :=
  t4477 ctx m h0 h7 h26 h79 h101 h143 h157 h180

theorem t4478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six52 (r1838 m) (Seeds.swap_last h47) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h32) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182))
    (fun h67 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => ctx.cL110 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h141 h69 h32 h28)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t4479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => ctx.cL312 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h141 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => t4478 ctx m h0 h7 h15 h28 h32 h47 h65 h80 h141 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.five17 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h65) (Seeds.swap_last h80) (Seeds.swap_last h184))
    (fun h185 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))

theorem t4480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit72 (r616 m) h47 (Seeds.swap_last h126) (Seeds.swap_first h141) h0 (Seeds.swap_last h80))
    (fun h127 => ctx.cL186 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last h65))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => ctx.cL143 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0))

theorem t4481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL175 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h141) (Seeds.swap_first h65) h16 h66)
    (fun h67 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => t4480 ctx m h0 h7 h16 h28 h32 h47 h65 h69 h80 h120 h141)
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t4482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => t4481 ctx m h0 h7 h16 h28 h32 h47 h65 h80 h120 h141 h158)
    (fun h121 => Seeds.six70 (r720 m) h16 (Seeds.swap_first h0) h80 h96 h32 h158 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL79 (r4080 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h156) (Seeds.swap_first h32) (Seeds.swap_first h28) h0)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t4482 ctx m h0 h7 h16 h28 h32 h47 h65 h80 h96 h141 h158)
    (fun h159 => ctx.cL52 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h96) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h32)) h16)
    (fun h160 => ctx.cL240 m h0 h7 h28 h47 h141 h160)
    (fun h161 => ctx.cL20 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)

theorem t4484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => ctx.cL175 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h141) (Seeds.swap_first h65) h16 h66)
    (fun h67 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL237 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h141) (Seeds.swap_first h47) (Seeds.swap_last h28))
    (fun h71 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t4485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit72 (r616 m) h47 (Seeds.swap_last h126) (Seeds.swap_first h141) h0 (Seeds.swap_last h80))
    (fun h127 => ctx.cL49 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_first h100) (Seeds.swap_first h0))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => t4484 ctx m h0 h7 h16 h28 h32 h47 h65 h129 h141)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => ctx.cL143 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h0))

theorem t4486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => t4483 ctx m h0 h7 h16 h28 h32 h47 h65 h80 h96 h141)
    (fun h97 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t4485 ctx m h0 h7 h16 h28 h32 h47 h65 h80 h100 h141)
    (fun h101 => Seeds.five2 (r72 m) h32 h0 h28 (Seeds.swap_first h101))

theorem t4487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t4479 ctx m h0 h7 h15 h28 h32 h47 h65 h80 h141)
    (fun h16 => t4486 ctx m h0 h7 h16 h28 h32 h47 h65 h80 h141)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h141 : W141 m) : False :=
  t4487 ctx m h0 h7 h28 h32 h47 h65 h80 h141

theorem t4488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h86 : W86 m) (h137 : W137 m) (h145 : W145 m) (h154 : W154 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL27 (r64 m) h42 h49 h55 h21 (Seeds.swap_last h86) (Seeds.swap_first h154))
    (fun h56 => ctx.cL18 (r4339 m) (Seeds.swap_first h56) (Seeds.swap_first h154) h7)
    (fun h57 => ctx.cL28 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h21 h57 h137)
    (fun h58 => ctx.cL29 (r2082 m) h154 (Seeds.swap_last (Seeds.swap_first h21)) (Seeds.swap_last (Seeds.swap_first h137)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h58)) (Seeds.swap_last h39))
    (fun h59 => ctx.cL30 (r679 m) (Seeds.swap_last h86) (Seeds.swap_last h49) (Seeds.swap_first h21) (Seeds.swap_first h59) h42 (Seeds.swap_last (Seeds.swap_first h145)))

theorem t4489 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h123 : W123 m) (h137 : W137 m) (h140 : W140 m) (h145 : W145 m) (h155 : W155 m) (h164 : W164 m) (h187 : W187 m) : False :=
  branch26 m
    (fun h156 => ctx.cL31 (r4503 m) (Seeds.swap_first h164) (Seeds.swap_first h137) (Seeds.swap_last h145) (Seeds.swap_first h155) (Seeds.swap_first h123) h156)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h159 => ctx.cL32 (r4713 m) (Seeds.swap_first h137) (Seeds.swap_first h164) (Seeds.swap_last h187) (Seeds.swap_first h155) h159 h140)
    (fun h160 => ctx.cL20 (r3801 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h160) h123)
    (fun h161 => ctx.cL33 (r3801 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) h155 h123 (Seeds.swap_last h164) (Seeds.swap_first h187))

theorem t4490 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h123 : W123 m) (h137 : W137 m) (h145 : W145 m) (h155 : W155 m) (h164 : W164 m) (h187 : W187 m) : False :=
  branch23 m
    (fun h138 => ctx.cL0 (r61 m) h42 h7 h138)
    (fun h139 => ctx.cL1 (r1121 m) h139 h145)
    (fun h140 => t4489 ctx m h28 h123 h137 h140 h145 h155 h164 h187)
    (fun h141 => ctx.cL34 (r3161 m) (Seeds.swap_first h141) (Seeds.swap_first h145) (Seeds.swap_last h123) (Seeds.swap_last h164) (Seeds.swap_last h155) (Seeds.swap_last (Seeds.swap_first h137)))
    (fun h142 => ctx.cL35 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) h142 (Seeds.swap_last (Seeds.swap_first h155)))
    (fun h143 => ctx.cL36 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h155)))

theorem t4491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h86 : W86 m) (h123 : W123 m) (h137 : W137 m) (h145 : W145 m) (h164 : W164 m) (h187 : W187 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r941 m) (Seeds.swap_last h21) (Seeds.swap_last h150))
    (fun h151 => ctx.cL24 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h145 h151 (Seeds.swap_first h42))
    (fun h152 => ctx.cL25 (r1739 m) (Seeds.swap_last h123) h187 (Seeds.swap_last h137) (Seeds.swap_first h145) h152)
    (fun h153 => ctx.cL26 (r382 m) h49 h42 (Seeds.swap_last h7) (Seeds.swap_last h86) h21 (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_first h153))
    (fun h154 => t4488 ctx m h0 h7 h21 h39 h42 h49 h86 h137 h145 h154)
    (fun h155 => t4490 ctx m h7 h28 h42 h123 h137 h145 h155 h164 h187)

theorem t4492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h86 : W86 m) (h123 : W123 m) (h137 : W137 m) (h145 : W145 m) (h164 : W164 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => t4491 ctx m h0 h7 h21 h28 h39 h42 h49 h86 h123 h137 h145 h164 h187)
    (fun h188 => ctx.cL20 (r1739 m) (Seeds.swap_last h123) h188 h164)
    (fun h189 => ctx.cL20 (r2817 m) (Seeds.swap_last h137) (Seeds.swap_last h189) (Seeds.swap_last h145))
    (fun h190 => ctx.cL1 (r2817 m) (Seeds.swap_last h137) h190)
    (fun h191 => ctx.cL37 (r1 m) h0 h7 h21 h28 h49 h191)

theorem t4493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h86 : W86 m) (h123 : W123 m) (h137 : W137 m) (h145 : W145 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1059 m) (Seeds.swap_last h39) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1185 m) (Seeds.swap_last h145) (Seeds.swap_last h163))
    (fun h164 => t4492 ctx m h0 h7 h21 h28 h39 h42 h49 h86 h123 h137 h145 h164)
    (fun h165 => ctx.cL20 (r2379 m) (Seeds.swap_last (Seeds.swap_first h39)) h165 h49)
    (fun h166 => ctx.cL1 (r2793 m) h137 h166)
    (fun h167 => ctx.cL38 (r1 m) h0 h7 h21 h28 h49 h65 h167)

theorem t4494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h86 : W86 m) (h123 : W123 m) (h137 : W137 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r939 m) (Seeds.swap_last h21) (Seeds.swap_last h144))
    (fun h145 => t4493 ctx m h0 h7 h21 h28 h39 h42 h49 h65 h86 h123 h137 h145)
    (fun h146 => ctx.cL20 (r173 m) (Seeds.swap_last h7) h86 h146)
    (fun h147 => ctx.cL0 (r379 m) h49 (Seeds.swap_last h7) (Seeds.swap_first h147))
    (fun h148 => ctx.cL0 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) h148)
    (fun h149 => ctx.cL20 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) (Seeds.swap_last h149))

theorem t4495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h86 : W86 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h133 => ctx.cL1 (r1057 m) (Seeds.swap_last h39) (Seeds.swap_last h133))
    (fun h134 => ctx.cL22 (r978 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h134) h49 h7)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL23 (r724 m) (Seeds.swap_first h0) h21 h7 h39 h49 h136 h65)
    (fun h137 => t4494 ctx m h0 h7 h21 h28 h39 h42 h49 h65 h86 h123 h137)

theorem t4496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r457 m) (Seeds.swap_last h49) (Seeds.swap_last h85))
    (fun h86 => t4495 ctx m h0 h7 h21 h28 h39 h42 h49 h65 h86 h123)
    (fun h87 => ctx.cL0 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) h87)
    (fun h88 => ctx.cL39 (r724 m) (Seeds.swap_first h0) h21 h7 h39 h49 h65 h88)
    (fun h89 => ctx.cL20 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h89)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L106 ctx, L239 ctx, L58 ctx, L109 ctx, L174 ctx, L100 ctx, L108 ctx, t4496 ctx⟩

end SevenDirections.Checked.B56
