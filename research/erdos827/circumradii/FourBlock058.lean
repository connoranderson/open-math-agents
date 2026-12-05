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
import FourLabels41
import FourLabels42
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 59. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B58

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL252 : ∀ m : Model G, W0 m → W7 m → W16 m → W100 m → W123 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL222 : ∀ m : Model G, W0 m → W7 m → W33 m → W81 m → W159 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL48 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W183 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL120 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W158 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL253 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W125 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL193 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W157 m → False
  cL194 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W158 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL127 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W182 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL19 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W121 m → W138 m → False
  cL208 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W138 m → W157 m → False
  cL183 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W100 m → W156 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL202 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W81 m → W120 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL75 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W46 m → W123 m → False
  cL212 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W70 m → W123 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL77 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W123 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL227 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W141 m → False
  cL185 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W184 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL230 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W80 m → W123 m → False
  cL256 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W123 m → W158 m → False
  cL223 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W100 m → W123 m → False
  cL226 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W123 m → W138 m → False
  cL201 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W123 m → W161 m → False
  cL205 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W123 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL204 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W123 m → W161 m → False
  cL181 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W138 m → W182 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL180 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W46 m → W138 m → False
  cL257 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W125 m → W141 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL76 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W69 m → W121 m → False
  cL72 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W98 m → False
  cL215 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W183 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL217 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W42 m → W80 m → W143 m → False
  cL23 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W64 m → W131 m → False
  cL39 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W131 m → W141 m → False
  cL40 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W131 m → False
  cL224 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W80 m → False
  cL38 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W65 m → W161 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL176 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W98 m → False
  cL155 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W130 m → False
  cL178 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W69 m → W123 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL199 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W142 m → False
  cL153 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W66 m → W82 m → W96 m → False
  cL245 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W69 m → W123 m → W131 m → False
  cL255 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W69 m → W123 m → W158 m → False
  cL196 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W141 m → W156 m → False
  cL207 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W63 m → W83 m → W157 m → False
  cL63 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W100 m → W180 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL259 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W61 m → W120 m → W160 m → False
  cL200 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W65 m → W120 m → False
  cL221 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W101 m → W120 m → W184 m → False
  cL198 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W125 m → W130 m → W185 m → False
  cL79 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W66 m → W127 m → W180 m → False
  cL228 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W80 m → W123 m → W143 m → False
  cL250 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W80 m → W124 m → W143 m → False
  cL239 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W81 m → W98 m → W140 m → False
  cL100 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W101 m → W143 m → W157 m → W180 m → False
  cL108 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W65 m → W80 m → W141 m → False
  ct4499 : ∀ m : Model G, W0 m → W7 m → W28 m → W42 m → W49 m → W65 m → W123 m → False
  ct4528 : ∀ m : Model G, W0 m → W7 m → W28 m → W42 m → W52 m → W65 m → W123 m → False
  ct4564 : ∀ m : Model G, W0 m → W7 m → W21 m → W28 m → W42 m → W53 m → W65 m → W123 m → False
  ct4580 : ∀ m : Model G, W0 m → W7 m → W22 m → W28 m → W42 m → W53 m → W65 m → W72 m → W88 m → W103 m → W123 m → W137 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct4586 : ∀ m : Model G, W0 m → W7 m → W28 m → W42 m → W65 m → W123 m → False
  ct4602 : ∀ m : Model G, W0 m → W7 m → W28 m → W43 m → W65 m → W123 m → False
  ct4603 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W162 m → False
  ct4654 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W65 m → W123 m → False
  ct4669 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W47 m → W65 m → W66 m → W80 m → W97 m → W123 m → False

theorem t4581 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h88 : W88 m) (h103 : W103 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => ctx.cL0 (r163 m) h72 h0 (Seeds.swap_first h132))
    (fun h133 => ctx.cL154 (r162 m) h72 h0 h65 (Seeds.swap_first h22) (Seeds.swap_first h53) (Seeds.swap_first h133))
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL155 (r1 m) h0 h7 h22 h28 h53 h65 h136)
    (fun h137 => ctx.ct4580 m h0 h7 h22 h28 h42 h53 h65 h72 h88 h103 h123 h137)

theorem t4582 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h88 : W88 m) (h123 : W123 m) : False :=
  branch17 m
    (fun h102 => ctx.cL153 (r1 m) h0 h7 h22 h28 h72 h88 h102)
    (fun h103 => t4581 ctx m h0 h7 h22 h28 h42 h53 h65 h72 h88 h103 h123)
    (fun h104 => ctx.cL176 (r1 m) h0 h7 h22 h28 h53 h65 h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r2531 m) h65 (Seeds.swap_last h106) (Seeds.swap_last h88))
    (fun h107 => ctx.cL1 (r3483 m) h53 h107)

theorem t4583 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h123 : W123 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r225 m) (Seeds.swap_last h72) (Seeds.swap_last h84))
    (fun h85 => ctx.cL150 (r402 m) h85 (Seeds.swap_last h7) (Seeds.swap_first h65) h53 (Seeds.swap_first h28) (Seeds.swap_first h22) h0)
    (fun h86 => ctx.cL151 (r1 m) h0 h7 h22 h28 h86 h123)
    (fun h87 => ctx.cL152 (r1492 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 (Seeds.swap_last h22) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h88 => t4582 ctx m h0 h7 h22 h28 h42 h53 h65 h72 h88 h123)
    (fun h89 => ctx.cL1 (r3481 m) h53 h89)

theorem t4584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch12 m
    (fun h72 => t4583 ctx m h0 h7 h22 h28 h42 h53 h65 h72 h123)
    (fun h73 => ctx.cL177 (r3010 m) (Seeds.swap_first h28) (Seeds.swap_last h53) (Seeds.swap_last h7) (Seeds.swap_first h65) h22 (Seeds.swap_last h73))
    (fun h74 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h75 => ctx.cL178 (r1 m) h0 h7 h22 h28 h53 h75 h123)
    (fun h76 => ctx.cL179 (r127 m) h7 h0 h76 h53 h123)
    (fun h77 => ctx.cL20 (r725 m) (Seeds.swap_first h0) h22 h77)

theorem t4585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL90 (r1 m) h0 h7 h20 h28 h53 h123)
    (fun h21 => ctx.ct4564 m h0 h7 h21 h28 h42 h53 h65 h123)
    (fun h22 => t4584 ctx m h0 h7 h22 h28 h42 h53 h65 h123)
    (fun h23 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t4586 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.ct4499 m h0 h7 h28 h42 h49 h65 h123)
    (fun h50 => ctx.cL44 (r1 m) h0 h7 h28 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.ct4528 m h0 h7 h28 h42 h52 h65 h123)
    (fun h53 => t4585 ctx m h0 h7 h28 h42 h53 h65 h123)

theorem t4587 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h131 : W131 m) (h139 : W139 m) (h158 : W158 m) (h188 : W188 m) : False :=
  branch24 m
    (fun h144 => ctx.cL181 (r1 m) h0 h7 h28 h123 h144 h188)
    (fun h145 => ctx.cL1 (r1121 m) h139 h145)
    (fun h146 => ctx.cL182 (r1287 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_first h131) (Seeds.swap_first h123) (Seeds.swap_last h146) (Seeds.swap_last h188))
    (fun h147 => ctx.cL183 (r1904 m) (Seeds.swap_last h147) (Seeds.swap_last h188) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h148 => ctx.cL1 (r2121 m) (Seeds.swap_last h148) (Seeds.swap_last h188))
    (fun h149 => ctx.cL184 (r1287 m) (Seeds.swap_last h158) (Seeds.swap_last h139) (Seeds.swap_first h131) (Seeds.swap_first h123) h149 (Seeds.swap_last h188))

theorem t4588 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h181 : W181 m) (h190 : W190 m) : False :=
  branch12 m
    (fun h72 => ctx.cL185 (r1 m) h0 h7 h28 h72 h123 h190)
    (fun h73 => ctx.cL186 (r2417 m) (Seeds.swap_first h69) (Seeds.swap_first h73) (Seeds.swap_last h65) h190 h100 h80)
    (fun h74 => ctx.cL88 (r1 m) h0 h7 h28 h74 h123)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL187 (r3291 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h181) (Seeds.swap_last h190) (Seeds.swap_last h100) (Seeds.swap_last h80) (Seeds.swap_first h69) (Seeds.swap_last h76))
    (fun h77 => ctx.cL1 (r2811 m) (Seeds.swap_last h77) h190)

theorem t4589 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h33 : W33 m) (h41 : W41 m) (h43 : W43 m) (h103 : W103 m) (h158 : W158 m) (h191 : W191 m) : False :=
  branch8 m
    (fun h48 => ctx.cL188 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_first h43) (Seeds.swap_first h48) (Seeds.swap_last h158) (Seeds.swap_first h103) h33 (Seeds.swap_last h41))
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL25 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h103) (Seeds.swap_first h41) (Seeds.swap_first h28) h33)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL189 (r4322 m) (Seeds.swap_first h20) (Seeds.swap_first h52) (Seeds.swap_first h41) (Seeds.swap_last h103) (Seeds.swap_first h191) h7)
    (fun h53 => ctx.cL20 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) (Seeds.swap_last h41))

theorem t4590 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h33 : W33 m) (h41 : W41 m) (h43 : W43 m) (h65 : W65 m) (h100 : W100 m) (h123 : W123 m) (h158 : W158 m) (h191 : W191 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => t4589 ctx m h7 h20 h28 h33 h41 h43 h103 h158 h191)
    (fun h104 => ctx.cL190 (r2895 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h104) h33 h41)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL1 (r2763 m) h41 h106)
    (fun h107 => ctx.cL1 (r3555 m) (Seeds.swap_last h107) (Seeds.swap_last h191))

theorem t4591 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h100 : W100 m) (h123 : W123 m) (h158 : W158 m) (h191 : W191 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL18 (r1132 m) (Seeds.swap_last h28) (Seeds.swap_last h40) (Seeds.swap_last h191))
    (fun h41 => t4590 ctx m h7 h20 h28 h33 h41 h43 h65 h100 h123 h158 h191)

theorem t4592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h100 : W100 m) (h123 : W123 m) (h158 : W158 m) (h191 : W191 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t4591 ctx m h0 h7 h20 h28 h33 h43 h65 h100 h123 h158 h191)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => ctx.cL191 (r1 m) h0 h7 h22 h28 h123 h191)
    (fun h23 => ctx.cL192 (r127 m) h7 h0 h23 h28 h123 h191)

theorem t4593 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h131 : W131 m) (h139 : W139 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => ctx.cL1 (r1865 m) h181 h187)
    (fun h188 => t4587 ctx m h0 h7 h28 h123 h131 h139 h158 h188)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => t4588 ctx m h0 h7 h28 h65 h69 h80 h100 h123 h181 h190)
    (fun h191 => t4592 ctx m h0 h7 h15 h28 h33 h43 h65 h100 h123 h158 h191)

theorem t4594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h131 : W131 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1737 m) (Seeds.swap_last h123) h180)
    (fun h181 => t4593 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h80 h100 h123 h131 h139 h158 h181)
    (fun h182 => ctx.cL20 (r1737 m) (Seeds.swap_last h123) h182 h158)
    (fun h183 => ctx.cL20 (r2697 m) (Seeds.swap_last h131) (Seeds.swap_last h183) (Seeds.swap_last h139))
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL37 m h0 h7 h15 h28 h43 h185)

theorem t4595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => t4594 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h80 h100 h123 h131 h139 h158)
    (fun h159 => ctx.cL20 (r2355 m) (Seeds.swap_last (Seeds.swap_first h33)) h159 h43)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL38 m h0 h7 h15 h28 h43 h65 h161)

theorem t4596 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r915 m) (Seeds.swap_last h15) (Seeds.swap_last h138))
    (fun h139 => t4595 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h80 h100 h123 h131 h139)
    (fun h140 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => ctx.cL0 (r373 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h141))
    (fun h142 => ctx.cL0 (r2433 m) (Seeds.swap_first h123) (Seeds.swap_last h131) h142)
    (fun h143 => ctx.cL20 (r2433 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t4597 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r913 m) (Seeds.swap_last h15) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1 (r1033 m) (Seeds.swap_last h33) (Seeds.swap_last h127))
    (fun h128 => ctx.cL22 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h128) h43 h7)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL23 (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h130 h65)
    (fun h131 => t4596 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h80 h100 h123 h131)

theorem t4598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL180 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h15 h7 h43 (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => t4597 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h80 h100 h123)
    (fun h101 => ctx.cL20 (r975 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h79))
    (fun h80 => t4598 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h80 h123)
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => ctx.cL39 (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h65 h82)
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4600 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1519 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h67 => ctx.cL20 (r2239 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_first h15))
    (fun h68 => ctx.cL21 (r722 m) (Seeds.swap_first h0) h15 h7 h33 h43 h68)
    (fun h69 => t4599 ctx m h0 h7 h15 h28 h33 h43 h65 h69 h123)
    (fun h70 => ctx.cL20 (r1927 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h71 => ctx.cL20 (r2647 m) h71 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t4601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL19 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)) h32 (Seeds.swap_last h0))
    (fun h33 => t4600 ctx m h0 h7 h15 h28 h33 h43 h65 h123)
    (fun h34 => ctx.cL40 (r722 m) (Seeds.swap_first h0) h15 h7 h34 h28 h43 h65)
    (fun h35 => ctx.cL41 m h0 h7 h15 h28 h35 h123)

theorem t4602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL17 m h0 h7 h14 h28 h43 h123)
    (fun h15 => t4601 ctx m h0 h7 h15 h28 h43 h65 h123)
    (fun h16 => ctx.cL42 m h0 h7 h16 h28 h43 h123)
    (fun h17 => ctx.cL43 (r126 m) h7 h0 h17 h28 h43 h123)

theorem t4603 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h162 : W162 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL193 (r1026 m) h162 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h73)))
    (fun h74 => ctx.cL88 (r1 m) h0 h7 h28 h74 h123)
    (fun h75 => ctx.cL194 (r1026 m) h162 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h75)))
    (fun h76 => ctx.cL195 (r127 m) h7 h0 h76 h123 h162)
    (fun h77 => ctx.cL89 (r1 m) h0 h7 h28 h77 h123)

theorem t4604 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h98 : W98 m) (h159 : W159 m) (h164 : W164 m) (h169 : W169 m) : False :=
  branch17 m
    (fun h102 => ctx.cL196 (r3989 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h169) (Seeds.swap_last h159) (Seeds.swap_first h98) (Seeds.swap_last h28) h164 (Seeds.swap_last (Seeds.swap_first h102)))
    (fun h103 => ctx.cL197 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h164) (Seeds.swap_last h46) (Seeds.swap_first h103) (Seeds.swap_last h35))
    (fun h104 => ctx.cL20 (r1133 m) (Seeds.swap_last h28) (Seeds.swap_last h164) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL198 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h46) (Seeds.swap_first h169) (Seeds.swap_first h28) h106 h164)
    (fun h107 => ctx.cL0 (r1133 m) (Seeds.swap_last h28) (Seeds.swap_last h164) (Seeds.swap_last h107))

theorem t4605 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) (h164 : W164 m) (h185 : W185 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1 (r1043 m) (Seeds.swap_last h127) h168)
    (fun h169 => t4604 ctx m h28 h35 h46 h65 h98 h159 h164 h169)
    (fun h170 => ctx.cL1 (r1385 m) h164 h170)
    (fun h171 => ctx.cL1 (r2669 m) (Seeds.swap_last h35) h171)
    (fun h172 => ctx.cL199 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h164) (Seeds.swap_last h46) (Seeds.swap_last h98) (Seeds.swap_last h35) h172)
    (fun h173 => ctx.cL200 (r2319 m) (Seeds.swap_first h127) (Seeds.swap_first h123) h159 (Seeds.swap_last h173) h164 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h138))

theorem t4606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h87 : W87 m) (h98 : W98 m) (h123 : W123 m) (h167 : W167 m) (h185 : W185 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL202 (r567 m) (Seeds.swap_last h98) (Seeds.swap_last h79) (Seeds.swap_last h66) h103 (Seeds.swap_first h87) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h104 => ctx.cL203 (r2921 m) (Seeds.swap_first h79) (Seeds.swap_first h87) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_last h104) (Seeds.swap_last h66))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL204 (r1 m) h0 h7 h28 h106 h123 h167)
    (fun h107 => ctx.cL1 (r3553 m) (Seeds.swap_last h107) (Seeds.swap_last h167))

theorem t4607 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h167 : W167 m) (h185 : W185 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => ctx.cL201 (r1 m) h0 h7 h28 h86 h123 h167)
    (fun h87 => t4606 ctx m h0 h7 h28 h65 h66 h79 h87 h98 h123 h167 h185)
    (fun h88 => ctx.cL205 (r1 m) h0 h7 h28 h88 h123 h167)
    (fun h89 => ctx.cL145 (r1 m) h0 h7 h28 h89 h123)

theorem t4608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch27 m
    (fun h162 => t4603 ctx m h0 h7 h28 h66 h123 h162)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => t4605 ctx m h28 h35 h46 h65 h98 h123 h127 h138 h159 h164 h185)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => t4607 ctx m h0 h7 h28 h65 h66 h79 h98 h123 h167 h185)

theorem t4609 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h52 : W52 m) (h79 : W79 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL210 (r3603 m) (Seeds.swap_first h14) (Seeds.swap_first h46) h7 h20 h52)
    (fun h21 => ctx.cL74 (r1580 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h123 h52 h28)
    (fun h22 => ctx.cL1 (r1323 m) h22 h52)
    (fun h23 => ctx.cL211 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) h52 h23 (Seeds.swap_first h138))

theorem t4610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h73 : W73 m) (h79 : W79 m) (h123 : W123 m) (h138 : W138 m) (h167 : W167 m) : False :=
  branch8 m
    (fun h48 => ctx.cL207 (r788 m) (Seeds.swap_first h48) h28 h7 (Seeds.swap_last (Seeds.swap_first h0)) h167 (Seeds.swap_first h123) (Seeds.swap_last h73))
    (fun h49 => ctx.cL208 (r2900 m) (Seeds.swap_first h49) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h0) (Seeds.swap_last h73))
    (fun h50 => ctx.cL209 (r1 m) h0 h7 h28 h50 h65 h73)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => t4609 ctx m h0 h7 h14 h28 h46 h52 h79 h123 h138)
    (fun h53 => ctx.cL1 (r3507 m) (Seeds.swap_last h53) h167)

theorem t4611 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h73 : W73 m) (h79 : W79 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch27 m
    (fun h162 => ctx.cL193 (r1026 m) h162 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h73)))
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL206 (r1 m) h0 h7 h28 h73 h123 h164)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => t4610 ctx m h0 h7 h14 h28 h46 h65 h73 h79 h123 h138 h167)

theorem t4612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h70 : W70 m) (h76 : W76 m) (h123 : W123 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL212 (r1 m) h0 h7 h28 h38 h76 h123)
    (fun h39 => ctx.cL213 (r979 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h14 (Seeds.swap_last (Seeds.swap_first h76)) (Seeds.swap_last h70))
    (fun h40 => ctx.cL20 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h40 h76)
    (fun h41 => ctx.cL35 (r3961 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h70)) h41 (Seeds.swap_last h76))

theorem t4613 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch12 m
    (fun h72 => ctx.cL25 (r2665 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h0)) h72)
    (fun h73 => t4611 ctx m h0 h7 h14 h28 h46 h65 h73 h79 h123 h138 h159)
    (fun h74 => ctx.cL88 (r1 m) h0 h7 h28 h74 h123)
    (fun h75 => ctx.cL25 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h65) (Seeds.swap_first h70) h75)
    (fun h76 => t4612 ctx m h0 h7 h14 h28 h35 h70 h76 h123)
    (fun h77 => ctx.cL89 (r1 m) h0 h7 h28 h77 h123)

theorem t4614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t4608 ctx m h0 h7 h28 h35 h46 h65 h66 h79 h98 h123 h127 h138 h159 h185)
    (fun h67 => ctx.cL0 (r2199 m) (Seeds.swap_first h67) h65 h79)
    (fun h68 => ctx.cL1 (r537 m) (Seeds.swap_last h68) h98)
    (fun h69 => ctx.cL57 m h0 h7 h14 h28 h46 h69 h98)
    (fun h70 => t4613 ctx m h0 h7 h14 h28 h35 h46 h65 h70 h79 h98 h123 h127 h138 h159)
    (fun h71 => ctx.cL20 (r2919 m) (Seeds.swap_first h79) (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t4615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1737 m) (Seeds.swap_last h123) h180)
    (fun h181 => ctx.cL47 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h35) (Seeds.swap_last h181) h7)
    (fun h182 => ctx.cL18 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h7))
    (fun h183 => ctx.cL20 (r927 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h183))
    (fun h184 => ctx.cL48 (r2 m) h0 h14 h28 h65 h184)
    (fun h185 => t4614 ctx m h0 h7 h14 h28 h35 h46 h65 h79 h98 h123 h127 h138 h159 h185)

theorem t4616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1041 m) (Seeds.swap_last h127) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL1 (r1275 m) (Seeds.swap_last h46) (Seeds.swap_last h158))
    (fun h159 => t4615 ctx m h0 h7 h14 h28 h35 h46 h65 h79 h98 h123 h127 h138 h159)
    (fun h160 => ctx.cL20 (r1623 m) (Seeds.swap_first h138) h123 (Seeds.swap_first h160))
    (fun h161 => ctx.cL61 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h161)) h65 (Seeds.swap_last h0))

theorem t4617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => t4616 ctx m h0 h7 h14 h28 h35 h46 h65 h79 h98 h123 h127 h138)
    (fun h139 => ctx.cL20 (r507 m) (Seeds.swap_last h14) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL62 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t4618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL46 m h0 h7 h14 h28 h35 h98 h126)
    (fun h127 => t4617 ctx m h0 h7 h14 h28 h35 h46 h65 h79 h98 h123 h127)
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL63 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) h0 (Seeds.swap_first h35) h130)
    (fun h131 => ctx.cL20 (r3 m) h0 h14 h131)

theorem t4619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL18 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h96)
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => t4618 ctx m h0 h7 h14 h28 h35 h46 h65 h79 h98 h123)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1 (r2643 m) h35 h100)
    (fun h101 => ctx.cL20 (r3963 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t4620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h85 : W85 m) (h97 : W97 m) (h104 : W104 m) (h109 : W109 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch15 m
    (fun h90 => ctx.cL216 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h182)) h109 h90)
    (fun h91 => ctx.cL1 (r585 m) (Seeds.swap_last h91) (Seeds.swap_last h109))
    (fun h92 => ctx.cL217 (r548 m) h109 (Seeds.swap_last h67) (Seeds.swap_first h35) (Seeds.swap_last h92) (Seeds.swap_last h14) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h93 => ctx.cL218 (r549 m) h109 (Seeds.swap_last h67) (Seeds.swap_first h93) h104 h65 (Seeds.swap_last h85))
    (fun h94 => ctx.cL219 (r3137 m) (Seeds.swap_first h81) (Seeds.swap_first h85) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h182) (Seeds.swap_last h104) h94)
    (fun h95 => ctx.cL220 (r3137 m) (Seeds.swap_first h81) (Seeds.swap_first h85) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h95) h67 (Seeds.swap_last h109))

theorem t4621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h85 : W85 m) (h97 : W97 m) (h104 : W104 m) (h126 : W126 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => t4620 ctx m h0 h14 h35 h65 h67 h81 h85 h97 h104 h109 h126 h182)
    (fun h110 => ctx.cL1 (r665 m) h104 h110)
    (fun h111 => ctx.cL1 (r2645 m) h35 h111)
    (fun h112 => ctx.cL221 (r3795 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h112) h28 (Seeds.swap_last h104))
    (fun h113 => ctx.cL222 (r2927 m) (Seeds.swap_first h85) (Seeds.swap_first h81) (Seeds.swap_last h104) (Seeds.swap_last h182) (Seeds.swap_first h113))

theorem t4622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h48 : W48 m) (h67 : W67 m) (h81 : W81 m) (h85 : W85 m) (h126 : W126 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r99 m) (Seeds.swap_last h18) (Seeds.swap_last h48))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL66 (r3603 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h81) h20 h48)
    (fun h21 => ctx.cL224 (r403 m) h85 (Seeds.swap_last h7) (Seeds.swap_first h81) h48 h46 (Seeds.swap_first h21) (Seeds.swap_last h14))
    (fun h22 => ctx.cL68 (r2239 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last h14) h22)
    (fun h23 => ctx.cL225 (r403 m) h85 (Seeds.swap_last h7) h48 h46 h23 (Seeds.swap_last h14))

theorem t4623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h67 : W67 m) (h81 : W81 m) (h85 : W85 m) (h107 : W107 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch8 m
    (fun h48 => t4622 ctx m h0 h7 h14 h35 h46 h48 h67 h81 h85 h126)
    (fun h49 => ctx.cL1 (r457 m) (Seeds.swap_last h49) (Seeds.swap_last h85))
    (fun h50 => ctx.cL44 (r1 m) h0 h7 h28 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL0 (r1091 m) h28 (Seeds.swap_last h52) h107)
    (fun h53 => ctx.cL1 (r3483 m) h53 h107)

theorem t4624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h85 : W85 m) (h97 : W97 m) (h123 : W123 m) (h126 : W126 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h103))
    (fun h104 => t4621 ctx m h0 h14 h28 h35 h46 h65 h67 h81 h85 h97 h104 h126 h161 h182)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL223 (r1 m) h0 h7 h28 h85 h106 h123)
    (fun h107 => t4623 ctx m h0 h7 h14 h28 h35 h46 h67 h81 h85 h107 h123 h126)

theorem t4625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h72 : W72 m) (h86 : W86 m) (h123 : W123 m) (h139 : W139 m) : False :=
  branch24 m
    (fun h144 => ctx.cL226 (r1 m) h0 h7 h28 h86 h123 h144)
    (fun h145 => ctx.cL1 (r1121 m) h139 h145)
    (fun h146 => ctx.cL20 (r173 m) (Seeds.swap_last h7) h86 h146)
    (fun h147 => ctx.cL227 (r1 m) h0 h7 h28 h72 h123 h147)
    (fun h148 => ctx.cL0 (r173 m) (Seeds.swap_last h7) h86 (Seeds.swap_last h148))
    (fun h149 => ctx.cL228 (r1 m) h0 h7 h28 h72 h86 h123 h149)

theorem t4626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h86 : W86 m) (h97 : W97 m) (h123 : W123 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch12 m
    (fun h72 => t4625 ctx m h0 h7 h28 h72 h86 h123 h139)
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => ctx.cL1 (r633 m) h74 h86)
    (fun h75 => ctx.cL229 (r2005 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h67) h86 h75 (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h76 => ctx.cL230 (r1 m) h0 h7 h28 h76 h86 h123)
    (fun h77 => ctx.cL20 (r4359 m) (Seeds.swap_first h86) (Seeds.swap_first h77) (Seeds.swap_first h65))

theorem t4627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h67 : W67 m) (h81 : W81 m) (h88 : W88 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL231 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h88 (Seeds.swap_last h14) (Seeds.swap_last h20) h46)
    (fun h21 => ctx.cL232 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h88 h139 h46)
    (fun h22 => ctx.cL68 (r2239 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last h14) h22)
    (fun h23 => ctx.cL1 (r2043 m) h23 h88)

theorem t4628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t4624 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h85 h97 h123 h126 h161 h182)
    (fun h86 => t4626 ctx m h0 h7 h28 h65 h67 h81 h86 h97 h123 h139 h182)
    (fun h87 => ctx.cL1 (r1817 m) h81 h87)
    (fun h88 => t4627 ctx m h0 h7 h14 h35 h46 h67 h81 h88 h126 h139)
    (fun h89 => ctx.cL145 (r1 m) h0 h7 h28 h89 h123)

theorem t4629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1737 m) (Seeds.swap_last h123) h180)
    (fun h181 => ctx.cL0 (r921 m) (Seeds.swap_last h126) h139 (Seeds.swap_last h181))
    (fun h182 => t4628 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h97 h123 h126 h139 h161 h182)
    (fun h183 => ctx.cL20 (r921 m) (Seeds.swap_last h126) h139 h183)
    (fun h184 => ctx.cL48 (r2 m) h0 h14 h28 h65 h184)
    (fun h185 => ctx.cL1 (r3441 m) (Seeds.swap_last h161) (Seeds.swap_last h185))

theorem t4630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL214 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h46 h156)
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => ctx.cL1 (r1275 m) (Seeds.swap_last h46) (Seeds.swap_last h158))
    (fun h159 => ctx.cL215 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67 h46 (Seeds.swap_first h159))
    (fun h160 => ctx.cL1 (r2667 m) (Seeds.swap_last h35) h160)
    (fun h161 => t4629 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h97 h123 h126 h139 h161)

theorem t4631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => t4630 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h97 h123 h126 h139)
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL1 (r1873 m) (Seeds.swap_last h81) (Seeds.swap_last h141))
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t4632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => t4631 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h97 h123 h126)
    (fun h127 => ctx.cL0 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h127))
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL71 m h0 h7 h14 h28 h123 h130)
    (fun h131 => ctx.cL20 (r3 m) h0 h14 h131)

theorem t4633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => t4632 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h97 h123)
    (fun h98 => ctx.cL72 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67 h46 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1 (r2643 m) h35 h100)
    (fun h101 => ctx.cL20 (r3963 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t4634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => ctx.cL64 (r156 m) h66 h0 h65 h81 h35 (Seeds.swap_first h46))
    (fun h67 => t4633 ctx m h0 h7 h14 h28 h35 h46 h65 h67 h81 h123)
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h70 => ctx.cL73 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h0 h70 h46 (Seeds.swap_first h35))
    (fun h71 => ctx.cL20 (r3135 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t4635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t4619 ctx m h0 h7 h14 h28 h35 h46 h65 h79 h123)
    (fun h80 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h81 => t4634 ctx m h0 h7 h14 h28 h35 h46 h65 h81 h123)
    (fun h82 => ctx.cL20 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => ctx.cL18 (r3248 m) (Seeds.swap_first h65) h83 h35)

theorem t4636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL1 (r481 m) h14 h32)
    (fun h33 => ctx.cL45 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h34 => ctx.cL1 (r1209 m) h34 h46)
    (fun h35 => t4635 ctx m h0 h7 h14 h28 h35 h46 h65 h123)

theorem t4637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h23 : W23 m) (h33 : W33 m) (h40 : W40 m) (h67 : W67 m) (h98 : W98 m) (h126 : W126 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => ctx.cL1 (r545 m) h98 h109)
    (fun h110 => ctx.cL237 (r1639 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h23) (Seeds.swap_last h40) (Seeds.swap_last h110))
    (fun h111 => ctx.cL238 (r2242 m) (Seeds.swap_last (Seeds.swap_first h67)) h111 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h40)) (Seeds.swap_first h17) h23)
    (fun h112 => ctx.cL0 (r977 m) h33 (Seeds.swap_last h40) h112)
    (fun h113 => ctx.cL20 (r977 m) h33 (Seeds.swap_last h40) (Seeds.swap_last h113))

theorem t4638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h40 : W40 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h133 : W133 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL235 (r2324 m) (Seeds.swap_first h133) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h40) (Seeds.swap_last h28) (Seeds.swap_first h20))
    (fun h21 => ctx.cL236 (r1368 m) (Seeds.swap_last h40) (Seeds.swap_last h133) (Seeds.swap_last h21) (Seeds.swap_last h28) h7 h65)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => t4637 ctx m h0 h17 h23 h33 h40 h67 h98 h126)

theorem t4639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h41 : W41 m) (h46 : W46 m) (h55 : W55 m) (h67 : W67 m) (h81 : W81 m) (h126 : W126 m) (h133 : W133 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL240 (r1639 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h20) (Seeds.swap_first h55) (Seeds.swap_last h41))
    (fun h21 => ctx.cL241 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h133 (Seeds.swap_last (Seeds.swap_first h41)) h33 h67)
    (fun h22 => ctx.cL52 (r1813 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139) (Seeds.swap_last h22) (Seeds.swap_last (Seeds.swap_first h46)) h55)
    (fun h23 => ctx.cL20 (r3619 m) (Seeds.swap_first h55) (Seeds.swap_first h17) (Seeds.swap_first h23))

theorem t4640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h41 : W41 m) (h46 : W46 m) (h67 : W67 m) (h81 : W81 m) (h126 : W126 m) (h133 : W133 m) (h139 : W139 m) : False :=
  branch9 m
    (fun h54 => ctx.cL239 (r1006 m) h133 h126 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_last h33) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h54)) (Seeds.swap_first h67))
    (fun h55 => t4639 ctx m h0 h7 h17 h33 h41 h46 h55 h67 h81 h126 h133 h139)
    (fun h56 => ctx.cL242 (r880 m) h126 h133 (Seeds.swap_first h0) (Seeds.swap_last h17) (Seeds.swap_last h33) (Seeds.swap_first h56))
    (fun h57 => ctx.cL1 (r1217 m) h46 h57)
    (fun h58 => ctx.cL0 (r2297 m) (Seeds.swap_first h33) (Seeds.swap_last h41) h58)
    (fun h59 => ctx.cL20 (r2297 m) (Seeds.swap_first h33) (Seeds.swap_last h41) (Seeds.swap_last h59))

theorem t4641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h133 : W133 m) (h139 : W139 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL234 (r2324 m) (Seeds.swap_first h133) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_last h28) (Seeds.swap_first h7))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => t4638 ctx m h0 h7 h17 h28 h33 h40 h65 h67 h98 h123 h126 h133)
    (fun h41 => t4640 ctx m h0 h7 h17 h33 h41 h46 h67 h81 h126 h133 h139)

theorem t4642 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h123 : W123 m) (h136 : W136 m) (h139 : W139 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch27 m
    (fun h162 => ctx.cL107 (r3399 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h123)) h162 h136)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL243 (r3399 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h164) h136)
    (fun h165 => ctx.cL244 (r3399 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h165) h136)
    (fun h166 => ctx.cL0 (r1715 m) h123 (Seeds.swap_last h136) h166)
    (fun h167 => ctx.cL20 (r1715 m) h123 (Seeds.swap_last h136) (Seeds.swap_last h167))

theorem t4643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h67 : W67 m) (h75 : W75 m) (h123 : W123 m) (h126 : W126 m) (h137 : W137 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL20 (r5 m) h0 h20 h137)
    (fun h21 => ctx.cL18 (r1579 m) (Seeds.swap_first h21) h75 h33)
    (fun h22 => ctx.cL245 (r1 m) h0 h7 h22 h28 h75 h123 h137)
    (fun h23 => ctx.cL246 (r1639 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h137) (Seeds.swap_last h23) (Seeds.swap_first h67))

theorem t4644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h67 : W67 m) (h123 : W123 m) (h126 : W126 m) (h137 : W137 m) : False :=
  branch12 m
    (fun h72 => ctx.cL229 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) h67 (Seeds.swap_last h137) (Seeds.swap_first h72) (Seeds.swap_last h33))
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => ctx.cL20 (r4735 m) (Seeds.swap_last (Seeds.swap_first h137)) (Seeds.swap_last (Seeds.swap_first h74)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h75 => t4643 ctx m h0 h7 h17 h28 h33 h67 h75 h123 h126 h137)
    (fun h76 => ctx.cL247 (r127 m) h7 h0 h76 h123 (Seeds.swap_last h137))
    (fun h77 => ctx.cL1 (r2809 m) (Seeds.swap_last h77) (Seeds.swap_last h137))

theorem t4645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r881 m) h126 h132)
    (fun h133 => t4641 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h98 h123 h126 h133 h139)
    (fun h134 => ctx.cL115 (r1 m) h0 h7 h28 h123 h134)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => t4642 ctx m h28 h123 h136 h139 h161 h184)
    (fun h137 => t4644 ctx m h0 h7 h17 h28 h33 h67 h123 h126 h137)

theorem t4646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1737 m) (Seeds.swap_last h123) h180)
    (fun h181 => ctx.cL0 (r921 m) (Seeds.swap_last h126) h139 (Seeds.swap_last h181))
    (fun h182 => ctx.cL233 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h7 h46 h67 h182)
    (fun h183 => ctx.cL20 (r921 m) (Seeds.swap_last h126) h139 h183)
    (fun h184 => t4645 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h98 h123 h126 h139 h161 h184)
    (fun h185 => ctx.cL1 (r3441 m) (Seeds.swap_last h161) (Seeds.swap_last h185))

theorem t4647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => ctx.cL1 (r1275 m) (Seeds.swap_last h46) (Seeds.swap_last h158))
    (fun h159 => ctx.cL79 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h160 => ctx.cL80 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h98) (Seeds.swap_last h160) (Seeds.swap_last h7) h17)
    (fun h161 => t4646 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h98 h123 h126 h139 h161)

theorem t4648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => t4647 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h98 h123 h126 h139)
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL1 (r1873 m) (Seeds.swap_last h81) (Seeds.swap_last h141))
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => ctx.cL86 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h67) h28 (Seeds.swap_first h0))

theorem t4649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => t4648 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h98 h123 h126)
    (fun h127 => ctx.cL1 (r1033 m) (Seeds.swap_last h33) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => ctx.cL87 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h131 h46 h7)

theorem t4650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL78 (r126 m) h7 h0 h17 h28 h97 h123)
    (fun h98 => t4649 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h98 h123)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r1089 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r975 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL0 (r2199 m) (Seeds.swap_first h67) h65 h79)
    (fun h80 => ctx.cL77 m h0 h7 h28 h46 h80 h123)
    (fun h81 => t4650 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h81 h123)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => ctx.cL20 (r2199 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem t4652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => ctx.cL76 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 (Seeds.swap_last h17) h7 (Seeds.swap_first h123) h66)
    (fun h67 => t4651 ctx m h0 h7 h17 h28 h33 h46 h65 h67 h123)
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => ctx.cL20 (r1921 m) h17 (Seeds.swap_last h69) (Seeds.swap_last h33))
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL89 m h0 h7 h28 h71 h123)

theorem t4653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL75 m h0 h7 h28 h32 h46 h123)
    (fun h33 => t4652 ctx m h0 h7 h17 h28 h33 h46 h65 h123)
    (fun h34 => ctx.cL1 (r1209 m) h34 h46)
    (fun h35 => ctx.cL18 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h35)) h123)

theorem t4654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => t4636 ctx m h0 h7 h14 h28 h46 h65 h123)
    (fun h15 => ctx.cL74 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 h46 h28)
    (fun h16 => ctx.cL1 (r1203 m) h16 h46)
    (fun h17 => t4653 ctx m h0 h7 h17 h28 h46 h65 h123)

theorem t4655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h28 : W28 m) (h32 : W32 m) (h66 : W66 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL186 (r160 m) h66 h73 h0 (Seeds.swap_last h20) (Seeds.swap_last h32) (Seeds.swap_last h131))
    (fun h74 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h75 => ctx.cL248 (r1 m) h0 h7 h20 h28 h75 h123)
    (fun h76 => ctx.cL187 (r723 m) (Seeds.swap_first h0) h15 h20 h32 h131 h66 h76)
    (fun h77 => ctx.cL89 (r1 m) h0 h7 h28 h77 h123)

theorem t4656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h39 : W39 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h104 : W104 m) (h156 : W156 m) : False :=
  branch8 m
    (fun h48 => ctx.cL105 (r1091 m) h28 (Seeds.swap_first h48) (Seeds.swap_last h47) h39 h32 (Seeds.swap_last h104) (Seeds.swap_first h97))
    (fun h49 => ctx.cL249 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h7 h49 h65 h104)
    (fun h50 => ctx.cL1 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h104))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL250 (r1021 m) h156 (Seeds.swap_last h28) (Seeds.swap_first h32) h39 (Seeds.swap_last h52) (Seeds.swap_first h97) h104)
    (fun h53 => ctx.cL251 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last h104) h53 (Seeds.swap_last h32))

theorem t4657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h104 : W104 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h39 => t4656 ctx m h0 h7 h28 h32 h39 h47 h65 h97 h104 h156)
    (fun h40 => ctx.cL20 (r4381 m) (Seeds.swap_first h104) (Seeds.swap_first h40) (Seeds.swap_first h28))
    (fun h41 => ctx.cL190 (r1021 m) h156 (Seeds.swap_last h28) (Seeds.swap_first h32) (Seeds.swap_last h41) (Seeds.swap_first h97) h104)

theorem t4658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r425 m) h97 h103)
    (fun h104 => t4657 ctx m h0 h7 h28 h32 h47 h65 h97 h104 h123 h156)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL252 (r1 m) h0 h7 h22 h106 h123)
    (fun h107 => ctx.cL18 (r3010 m) (Seeds.swap_first h28) h107 h22)

theorem t4659 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h47 : W47 m) (h80 : W80 m) (h139 : W139 m) : False :=
  branch8 m
    (fun h48 => ctx.cL107 (r3385 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h7) (Seeds.swap_first h48) (Seeds.swap_last h23))
    (fun h49 => ctx.cL244 (r3385 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h7) (Seeds.swap_first h49) (Seeds.swap_last h23))
    (fun h50 => ctx.cL0 (r1451 m) (Seeds.swap_first h7) h23 h50)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL243 (r3385 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h52) (Seeds.swap_last h23))
    (fun h53 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t4660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t4655 ctx m h0 h7 h15 h20 h28 h32 h66 h123 h131)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => t4658 ctx m h0 h7 h22 h28 h32 h47 h65 h97 h123 h156)
    (fun h23 => t4659 ctx m h7 h23 h28 h47 h80 h139)

theorem t4661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h164 : W164 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL254 (r1 m) h0 h7 h22 h28 h73 h123)
    (fun h74 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h75 => ctx.cL255 (r1 m) h0 h7 h22 h28 h75 h123 h164)
    (fun h76 => ctx.cL256 (r1 m) h0 h7 h28 h76 h123 h164)
    (fun h77 => ctx.cL20 (r725 m) (Seeds.swap_first h0) h22 h77)

theorem t4662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h164 : W164 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL120 (r1 m) h0 h7 h20 h28 h123 h164)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => t4661 ctx m h0 h7 h22 h28 h66 h123 h164)
    (fun h23 => ctx.cL127 (r127 m) h7 h0 h23 h28 h123 (Seeds.swap_last h164))

theorem t4663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h39 : W39 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h104 : W104 m) (h159 : W159 m) : False :=
  branch8 m
    (fun h48 => ctx.cL105 (r1091 m) h28 (Seeds.swap_first h48) (Seeds.swap_last h47) h39 h32 (Seeds.swap_last h104) (Seeds.swap_first h97))
    (fun h49 => ctx.cL249 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h7 h49 h65 h104)
    (fun h50 => ctx.cL1 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h104))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL258 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_last h104) (Seeds.swap_last h52) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h53 => ctx.cL251 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last h104) h53 (Seeds.swap_last h32))

theorem t4664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h104 : W104 m) (h123 : W123 m) (h159 : W159 m) (h167 : W167 m) : False :=
  branch6 m
    (fun h36 => ctx.cL257 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h167) (Seeds.swap_first h97) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h36))
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h39 => t4663 ctx m h0 h7 h28 h32 h39 h47 h65 h97 h104 h159)
    (fun h40 => ctx.cL20 (r4381 m) (Seeds.swap_first h104) (Seeds.swap_first h40) (Seeds.swap_first h28))
    (fun h41 => ctx.cL259 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h32) h41)

theorem t4665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h159 : W159 m) (h167 : W167 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r425 m) h97 h103)
    (fun h104 => t4664 ctx m h0 h7 h28 h32 h47 h65 h97 h104 h123 h159 h167)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL204 (r1 m) h0 h7 h28 h106 h123 h167)
    (fun h107 => ctx.cL1 (r3553 m) (Seeds.swap_last h107) (Seeds.swap_last h167))

theorem t4666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h159 : W159 m) : False :=
  branch27 m
    (fun h162 => ctx.cL253 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) h162 (Seeds.swap_last h47) (Seeds.swap_first h97) h32)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => t4662 ctx m h0 h7 h15 h28 h66 h123 h164)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => t4665 ctx m h0 h7 h28 h32 h47 h65 h97 h123 h159 h167)

theorem t4667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t4660 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h80 h97 h123 h131 h139 h156)
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => ctx.cL100 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h66) h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65))
    (fun h159 => t4666 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h97 h123 h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL20 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)

theorem t4668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r915 m) (Seeds.swap_last h15) (Seeds.swap_last h138))
    (fun h139 => t4667 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h80 h97 h123 h131 h139)
    (fun h140 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => ctx.cL108 m h0 h7 h28 h32 h47 h65 h80 h141)
    (fun h142 => ctx.cL0 (r2433 m) (Seeds.swap_first h123) (Seeds.swap_last h131) h142)
    (fun h143 => ctx.cL20 (r2433 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t4669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r913 m) (Seeds.swap_last h15) (Seeds.swap_last h126))
    (fun h127 => ctx.cL93 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h127 (Seeds.swap_last (Seeds.swap_first h47)) h32 h28)
    (fun h128 => ctx.cL0 (r27 m) (Seeds.swap_last h0) h32 (Seeds.swap_last h128))
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL20 (r27 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => t4668 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h80 h97 h123 h131)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t4586 ctx, t4602 ctx, t4603 ctx, t4654 ctx, t4669 ctx⟩

end SevenDirections.Checked.B58
