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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 60. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B59

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL133 : ∀ m : Model G, W0 m → W7 m → W27 m → W64 m → W159 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL48 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W183 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL120 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W158 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL253 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W125 m → False
  cL113 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W123 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL304 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W43 m → W83 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL262 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W100 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL127 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W182 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL301 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W82 m → W121 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL287 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W159 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL125 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W142 m → W157 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL91 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W79 m → W123 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL256 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W123 m → W158 m → False
  cL204 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W123 m → W161 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL293 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W99 m → W126 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL112 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W129 m → W139 m → False
  cL116 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W125 m → W128 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL154 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W100 m → W124 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL148 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W100 m → W159 m → False
  cL132 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W138 m → W157 m → False
  cL131 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W47 m → W100 m → W158 m → False
  cL257 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W47 m → W125 m → W141 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL283 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W121 m → W139 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL292 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W127 m → W139 m → False
  cL118 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W98 m → False
  cL110 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W129 m → W139 m → False
  cL269 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W42 m → W161 m → False
  cL264 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W65 m → W120 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL267 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W80 m → W126 m → False
  cL279 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W98 m → W125 m → False
  cL268 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W83 m → W125 m → W126 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL303 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W83 m → W125 m → False
  cL275 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W125 m → W143 m → False
  cL308 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W64 m → W120 m → W139 m → False
  cL104 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W65 m → False
  cL273 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W80 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL176 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W98 m → False
  cL155 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W130 m → False
  cL178 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W69 m → W123 m → False
  cL153 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W66 m → W82 m → W96 m → False
  cL156 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W65 m → W66 m → False
  cL285 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W79 m → W126 m → False
  cL299 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W47 m → W69 m → W127 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL271 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W125 m → W138 m → W182 m → False
  cL259 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W61 m → W120 m → W160 m → False
  cL272 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W121 m → W139 m → False
  cL295 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W156 m → W184 m → False
  cL167 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W120 m → W143 m → False
  cL284 : ∀ m : Model G, W0 m → W7 m → W26 m → W66 m → W96 m → W125 m → W182 m → False
  cL307 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W96 m → W125 m → W182 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL149 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W47 m → W64 m → W130 m → False
  cL109 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W47 m → W66 m → W100 m → False
  cL174 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W66 m → W139 m → False
  ct4586 : ∀ m : Model G, W0 m → W7 m → W28 m → W42 m → W65 m → W123 m → False
  ct4602 : ∀ m : Model G, W0 m → W7 m → W28 m → W43 m → W65 m → W123 m → False
  ct4603 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W162 m → False
  ct4654 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W65 m → W123 m → False
  ct4669 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W47 m → W65 m → W66 m → W80 m → W97 m → W123 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cK77 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W123 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  ct4752 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W42 m → W66 m → W82 m → W130 m → W160 m → False

theorem t4670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL92 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) h66 (Seeds.swap_first h28) (Seeds.swap_last h80) h15 (Seeds.swap_last h7))
    (fun h97 => ctx.ct4669 m h0 h7 h15 h28 h32 h47 h65 h66 h80 h97 h123)
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL109 m h0 h7 h15 h28 h32 h47 h66 h100)
    (fun h101 => ctx.cL20 (r3651 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28)

theorem t4671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL91 m h0 h7 h28 h32 h79 h123)
    (fun h80 => t4670 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h80 h123)
    (fun h81 => ctx.cL20 (r3361 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => ctx.cL110 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h82 h123 h28 h32)
    (fun h83 => ctx.cL1 (r3361 m) h47 h83)

theorem t4672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => t4671 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h123)
    (fun h67 => ctx.cL111 (r722 m) (Seeds.swap_first h0) h15 h28 (Seeds.swap_last (Seeds.swap_first h47)) h67 h65)
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => ctx.cL112 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h69 h123 h28 h32)
    (fun h70 => ctx.cL113 m h0 h7 h15 h28 h70 h123)
    (fun h71 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t4673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h123 : W123 m) (h162 : W162 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL260 (r1 m) h0 h7 h20 h28 h123 h162)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => ctx.cL261 (r1 m) h0 h7 h22 h28 h123 h162)
    (fun h23 => ctx.cL262 (r1026 m) h162 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h23)))

theorem t4674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h41 : W41 m) (h48 : W48 m) (h69 : W69 m) (h130 : W130 m) (h133 : W133 m) (h164 : W164 m) : False :=
  branch12 m
    (fun h72 => ctx.cL123 (r853 m) h15 (Seeds.swap_first h0) (Seeds.swap_last h22) h130 h133 (Seeds.swap_last h41) (Seeds.swap_first h72))
    (fun h73 => ctx.cL0 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_first h133))
    (fun h74 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL124 (r1 m) h0 h7 h22 h28 h48 h76 h164)
    (fun h77 => ctx.cL20 (r725 m) (Seeds.swap_first h0) h22 h77)

theorem t4675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h41 : W41 m) (h48 : W48 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h164 : W164 m) : False :=
  branch22 m
    (fun h132 => ctx.cL122 (r1 m) h0 h7 h22 h28 h41 h65 h132)
    (fun h133 => t4674 ctx m h0 h7 h15 h22 h28 h41 h48 h69 h130 h133 h164)
    (fun h134 => ctx.cL1 (r1377 m) (Seeds.swap_last h134) h164)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL125 (r4465 m) (Seeds.swap_last (Seeds.swap_first h22)) (Seeds.swap_first h136) (Seeds.swap_last (Seeds.swap_first h41)) h15 h130 h33)
    (fun h137 => ctx.cL126 (r3759 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h159)) h123 h137 (Seeds.swap_last h164))

theorem t4676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h48 : W48 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h164 : W164 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL104 (r1 m) h0 h7 h22 h28 h37 h48 h65)
    (fun h38 => ctx.cL121 (r1091 m) h28 (Seeds.swap_first h48) (Seeds.swap_last h47) (Seeds.swap_last h164) h38 (Seeds.swap_last h98))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL1 (r1371 m) (Seeds.swap_last h40) h164)
    (fun h41 => t4675 ctx m h0 h7 h15 h22 h28 h33 h41 h48 h65 h69 h123 h130 h140 h159 h164)

theorem t4677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h164 : W164 m) : False :=
  branch8 m
    (fun h48 => t4676 ctx m h0 h7 h15 h22 h28 h33 h47 h48 h65 h69 h98 h123 h130 h140 h159 h164)
    (fun h49 => ctx.cL42 (r1 m) h0 h7 h22 h28 h49 h123)
    (fun h50 => ctx.cL263 (r1 m) h0 h7 h22 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1395 m) (Seeds.swap_last h52) (Seeds.swap_last h164))
    (fun h53 => ctx.cL264 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h164) (Seeds.swap_last h47) (Seeds.swap_last h53) (Seeds.swap_last h98) h33)

theorem t4678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h164 : W164 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL120 (r1 m) h0 h7 h20 h28 h123 h164)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => t4677 ctx m h0 h7 h15 h22 h28 h33 h47 h65 h69 h98 h123 h130 h140 h159 h164)
    (fun h23 => ctx.cL127 (r127 m) h7 h0 h23 h28 h123 (Seeds.swap_last h164))

theorem t4679 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h167 : W167 m) (h185 : W185 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => ctx.cL74 (r1868 m) h187 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h167) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h188 => ctx.cL265 (r3873 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_first h185) (Seeds.swap_last h159) h188 h167)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL68 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h65) h69 h185 (Seeds.swap_last h190))
    (fun h191 => ctx.cL1 (r3561 m) (Seeds.swap_last h167) (Seeds.swap_last h191))

theorem t4680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch27 m
    (fun h162 => t4673 ctx m h0 h7 h15 h28 h123 h162)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => t4678 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h98 h123 h130 h140 h159 h164)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => t4679 ctx m h7 h28 h65 h69 h79 h98 h123 h130 h140 h159 h167 h185)

theorem t4681 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h47 : W47 m) (h48 : W48 m) (h82 : W82 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r917 m) (Seeds.swap_last h15) h150)
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL266 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 h152 h47 h48)
    (fun h153 => ctx.cL1 (r1955 m) h130 h153)
    (fun h154 => ctx.cL267 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h82 h140 h154 h48)
    (fun h155 => ctx.cL268 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h82 (Seeds.swap_last h155) h47 h48)

theorem t4682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h28 : W28 m) (h47 : W47 m) (h82 : W82 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch8 m
    (fun h48 => t4681 ctx m h7 h15 h20 h47 h48 h82 h130 h140)
    (fun h49 => ctx.cL17 (r1 m) h0 h7 h20 h28 h49 h123)
    (fun h50 => ctx.cL1 (r603 m) h20 h50)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL121 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h82 h140 h52)
    (fun h53 => ctx.cL90 (r1 m) h0 h7 h20 h28 h53 h123)

theorem t4683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h41 : W41 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h118 : W118 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL272 (r4141 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h118) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h85))
    (fun h86 => ctx.cL273 (r1 m) h0 h7 h22 h28 h41 h65 h86)
    (fun h87 => ctx.cL152 (r1492 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 (Seeds.swap_last h22) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h88 => ctx.cL20 (r4821 m) (Seeds.swap_first h118) (Seeds.swap_last (Seeds.swap_first h88)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h89 => ctx.cL1 (r3491 m) h89 h118)

theorem t4684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h41 : W41 m) (h47 : W47 m) (h48 : W48 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch19 m
    (fun h114 => ctx.cL270 (r3685 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h47) h114 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h28) h41)
    (fun h115 => ctx.cL1 (r569 m) (Seeds.swap_last h98) h115)
    (fun h116 => ctx.cL271 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h82 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h48) (Seeds.swap_last h116))
    (fun h117 => ctx.cL1 (r3365 m) h47 h117)
    (fun h118 => t4683 ctx m h0 h7 h22 h28 h41 h65 h69 h82 h98 h118 h123 h185)
    (fun h119 => ctx.cL274 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h48) (Seeds.swap_last h119) (Seeds.swap_last h41))

theorem t4685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h48 : W48 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL104 (r1 m) h0 h7 h22 h28 h37 h48 h65)
    (fun h38 => ctx.cL269 (r110 m) (Seeds.swap_last h48) h38 h22 h28 h7 (Seeds.swap_last h0) (Seeds.swap_first h123))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL1 (r1321 m) h22 h40)
    (fun h41 => t4684 ctx m h0 h7 h15 h22 h28 h33 h41 h47 h48 h65 h69 h82 h98 h123 h159 h185)

theorem t4686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch8 m
    (fun h48 => t4685 ctx m h0 h7 h15 h22 h28 h33 h47 h48 h65 h69 h82 h98 h123 h159 h185)
    (fun h49 => ctx.cL42 (r1 m) h0 h7 h22 h28 h49 h123)
    (fun h50 => ctx.cL263 (r1 m) h0 h7 h22 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1323 m) h22 h52)
    (fun h53 => ctx.cL275 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h140 h82 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h53))

theorem t4687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t4682 ctx m h0 h7 h15 h20 h28 h47 h82 h123 h130 h140)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => t4686 ctx m h0 h7 h15 h22 h28 h33 h47 h65 h69 h82 h98 h123 h140 h159 h185)
    (fun h23 => ctx.cL276 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h23 h82 h140 h47)

theorem t4688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t4680 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h79 h98 h123 h130 h140 h159 h185)
    (fun h80 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => t4687 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h82 h98 h123 h130 h140 h159 h185)
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h159 => t4688 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h98 h123 h130 h140 h159 h185)
    (fun h160 => ctx.cL0 (r1713 m) h123 (Seeds.swap_last h130) h160)
    (fun h161 => ctx.cL20 (r1713 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))

theorem t4690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) (h130 : W130 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL18 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h96)
    (fun h97 => ctx.cL119 (r914 m) (Seeds.swap_last h15) h140 (Seeds.swap_first h7) (Seeds.swap_last h33) (Seeds.swap_last h97))
    (fun h98 => t4689 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h98 h123 h130 h140 h185)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL130 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 (Seeds.swap_last (Seeds.swap_first h47)) h140 h100)
    (fun h101 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t4691 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h97 : W97 m) (h116 : W116 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) (h188 : W188 m) : False :=
  branch27 m
    (fun h162 => ctx.cL25 (r3201 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h158)) h162)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL20 (r1739 m) (Seeds.swap_last h123) h188 h164)
    (fun h165 => ctx.cL278 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 h116 (Seeds.swap_first h28) (Seeds.swap_first h165) (Seeds.swap_first h33))
    (fun h166 => ctx.cL0 (r1739 m) (Seeds.swap_last h123) h188 (Seeds.swap_last h166))
    (fun h167 => ctx.cL279 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 h116 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h167) (Seeds.swap_first h33))

theorem t4692 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h116 : W116 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => ctx.cL277 (r3187 m) (Seeds.swap_first h187) (Seeds.swap_last (Seeds.swap_first h65)) h185 (Seeds.swap_last h80) (Seeds.swap_first h116) h69)
    (fun h188 => t4691 ctx m h28 h33 h47 h97 h116 h123 h141 h158 h185 h188)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL280 (r2943 m) (Seeds.swap_first h97) (Seeds.swap_first h65) h116 (Seeds.swap_last h190))
    (fun h191 => ctx.cL281 (r447 m) (Seeds.swap_last h97) (Seeds.swap_last h80) h116 (Seeds.swap_first h65) (Seeds.swap_first h69) (Seeds.swap_last h191))

theorem t4693 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h48 : W48 m) (h80 : W80 m) (h97 : W97 m) (h119 : W119 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r113 m) (Seeds.swap_last h48) (Seeds.swap_last h54))
    (fun h55 => ctx.cL282 (r1091 m) h28 (Seeds.swap_first h48) (Seeds.swap_last h158) h55 (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h119)))
    (fun h56 => ctx.cL283 (r3679 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) h119 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h56) (Seeds.swap_last h7) h48)
    (fun h57 => ctx.cL284 (r1035 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h28) h57 (Seeds.swap_first h48) h97 h119)
    (fun h58 => ctx.cL285 (r1091 m) h28 (Seeds.swap_first h48) (Seeds.swap_last h47) (Seeds.swap_last h158) h33 h58 (Seeds.swap_first h97))
    (fun h59 => ctx.cL1 (r4205 m) h59 h119)

theorem t4694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h49 : W49 m) (h80 : W80 m) (h119 : W119 m) (h123 : W123 m) (h141 : W141 m) : False :=
  branch3 m
    (fun h18 => ctx.cL286 (r3679 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) h119 (Seeds.swap_last (Seeds.swap_first h15)) h49 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL17 (r1 m) h0 h7 h20 h28 h49 h123)
    (fun h21 => ctx.cL1 (r857 m) h15 h21)
    (fun h22 => ctx.cL48 (r857 m) h15 (Seeds.swap_last h22) h141 (Seeds.swap_last (Seeds.swap_first h47)) h119)
    (fun h23 => ctx.cL43 (r127 m) h7 h0 h23 h28 h49 h123)

theorem t4695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h80 : W80 m) (h97 : W97 m) (h119 : W119 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch8 m
    (fun h48 => t4693 ctx m h7 h15 h28 h33 h47 h48 h80 h97 h119 h158)
    (fun h49 => t4694 ctx m h0 h7 h15 h28 h47 h49 h80 h119 h123 h141)
    (fun h50 => ctx.cL44 (r1 m) h0 h7 h28 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL20 (r4085 m) (Seeds.swap_first h47) (Seeds.swap_last h119) (Seeds.swap_last h52))
    (fun h53 => ctx.cL0 (r4085 m) (Seeds.swap_first h47) (Seeds.swap_last h119) h53)

theorem t4696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r449 m) (Seeds.swap_last h97) h114)
    (fun h115 => ctx.cL1 (r563 m) (Seeds.swap_last h80) h115)
    (fun h116 => t4692 ctx m h28 h33 h47 h65 h69 h80 h97 h116 h123 h141 h158 h185)
    (fun h117 => ctx.cL1 (r3365 m) h47 h117)
    (fun h118 => ctx.cL276 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 h118 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h33))
    (fun h119 => t4695 ctx m h0 h7 h15 h28 h33 h47 h80 h97 h119 h123 h141 h158)

theorem t4697 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h33 : W33 m) (h38 : W38 m) (h47 : W47 m) (h100 : W100 m) (h103 : W103 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch18 m
    (fun h108 => ctx.cL287 (r1035 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h108) h103)
    (fun h109 => ctx.cL18 (r431 m) h103 h109 (Seeds.swap_last h185))
    (fun h110 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h111 => ctx.cL1 (r2657 m) h100 h111)
    (fun h112 => ctx.cL288 (r2656 m) h100 (Seeds.swap_last h112) (Seeds.swap_last (Seeds.swap_first h33)) h103 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h47))
    (fun h113 => ctx.cL289 (r1261 m) h158 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h47)) h38 (Seeds.swap_last h113) (Seeds.swap_first h103))

theorem t4698 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h103 : W103 m) (h123 : W123 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch6 m
    (fun h36 => ctx.cL0 (r765 m) (Seeds.swap_first h36) h28 h103)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => t4697 ctx m h28 h33 h38 h47 h100 h103 h158 h185)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL20 (r2947 m) (Seeds.swap_first h103) (Seeds.swap_first h28) (Seeds.swap_first h40))
    (fun h41 => ctx.cL290 (r975 m) h33 (Seeds.swap_last h28) (Seeds.swap_last h41) (Seeds.swap_last (Seeds.swap_first h47)) h100 h103)

theorem t4699 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h33 : W33 m) (h38 : W38 m) (h47 : W47 m) (h100 : W100 m) (h106 : W106 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch34 m
    (fun h204 => ctx.cL293 (r2716 m) (Seeds.swap_last h100) h204 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h38) (Seeds.swap_first h47))
    (fun h205 => ctx.cL1 (r2717 m) (Seeds.swap_last h100) h205)
    (fun h206 => ctx.cL1 (r2837 m) (Seeds.swap_last h106) h206)
    (fun h207 => ctx.cL1 (r3449 m) (Seeds.swap_last h185) h207)
    (fun h208 => ctx.cL157 (r4107 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h208) (Seeds.swap_last h106) h38)
    (fun h209 => ctx.cL0 (r4037 m) (Seeds.swap_last (Seeds.swap_first h100)) h209 (Seeds.swap_last h106))

theorem t4700 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h106 : W106 m) (h123 : W123 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch6 m
    (fun h36 => ctx.cL292 (r977 m) h33 (Seeds.swap_first h36) (Seeds.swap_last h28) h158 (Seeds.swap_last (Seeds.swap_first h47)) h100 h106)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => t4699 ctx m h28 h33 h38 h47 h100 h106 h158 h185)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL20 (r4693 m) (Seeds.swap_first h106) (Seeds.swap_last (Seeds.swap_first h40)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h41 => ctx.cL1 (r2763 m) h41 h106)

theorem t4701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h107 : W107 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch27 m
    (fun h162 => ctx.cL25 (r3201 m) (Seeds.swap_last (Seeds.swap_first h141)) h185 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h158)) h162)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL0 (r1133 m) (Seeds.swap_last h28) (Seeds.swap_last h164) (Seeds.swap_last h107))
    (fun h165 => ctx.cL161 (r3283 m) (Seeds.swap_first h165) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h107) (Seeds.swap_last h100) (Seeds.swap_last h47) (Seeds.swap_first h33))
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => ctx.cL1 (r3553 m) (Seeds.swap_last h107) (Seeds.swap_last h167))

theorem t4702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h100 : W100 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => t4698 ctx m h7 h28 h33 h47 h100 h103 h123 h158 h185)
    (fun h104 => ctx.cL291 (r1035 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) h100 h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => t4700 ctx m h7 h28 h33 h47 h100 h106 h123 h158 h185)
    (fun h107 => t4701 ctx m h0 h7 h28 h33 h47 h100 h107 h123 h141 h158 h185)

theorem t4703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h123 : W123 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL132 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h15 h7 (Seeds.swap_last h96) h80)
    (fun h97 => t4696 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h80 h97 h123 h141 h158 h185)
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => t4702 ctx m h0 h7 h28 h33 h47 h65 h100 h123 h141 h158 h185)
    (fun h101 => ctx.cL1 (r3435 m) (Seeds.swap_last h101) (Seeds.swap_last h185))

theorem t4704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h123 : W123 m) (h130 : W130 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1035 m) (Seeds.swap_last h33) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => t4703 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h80 h123 h141 h158 h185)
    (fun h159 => ctx.cL0 (r1839 m) h141 (Seeds.swap_last h123) (Seeds.swap_first h159))
    (fun h160 => ctx.cL0 (r1713 m) h123 (Seeds.swap_last h130) h160)
    (fun h161 => ctx.cL20 (r1713 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))

theorem t4705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) (h130 : W130 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL131 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h15 (Seeds.swap_last (Seeds.swap_first h47)) h141 h79)
    (fun h80 => t4704 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h80 h123 h130 h141 h185)
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => ctx.cL148 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h15 h7 h141 h82)
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r915 m) (Seeds.swap_last h15) (Seeds.swap_last h138))
    (fun h139 => ctx.cL118 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h123) h139)
    (fun h140 => t4690 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h123 h130 h140 h185)
    (fun h141 => t4705 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h123 h130 h141 h185)
    (fun h142 => ctx.cL1 (r1953 m) h130 h142)
    (fun h143 => ctx.cL1 (r3417 m) (Seeds.swap_last h143) h185)

theorem t4707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1737 m) (Seeds.swap_last h123) h180)
    (fun h181 => ctx.cL116 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h47)) h33)
    (fun h182 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => ctx.cL117 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h47)) h184)
    (fun h185 => t4706 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h123 h130 h185)

theorem t4708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r913 m) (Seeds.swap_last h15) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1 (r1033 m) (Seeds.swap_last h33) (Seeds.swap_last h127))
    (fun h128 => ctx.cL115 m h0 h7 h28 h123 h128)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => t4707 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h123 h130)
    (fun h131 => ctx.cL149 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h15 h7 (Seeds.swap_last (Seeds.swap_first h47)) h131 h65)

theorem t4709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1519 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h67 => ctx.cL20 (r2239 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_first h15))
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => t4708 ctx m h0 h7 h15 h28 h33 h47 h65 h69 h123)
    (fun h70 => ctx.cL20 (r1927 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h71 => ctx.cL20 (r2647 m) h71 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t4710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => t4672 ctx m h0 h7 h15 h28 h32 h47 h65 h123)
    (fun h33 => t4709 ctx m h0 h7 h15 h28 h33 h47 h65 h123)
    (fun h34 => ctx.cL0 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_last h47) h34)
    (fun h35 => ctx.cL20 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t4711 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h38 : W38 m) (h47 : W47 m) (h97 : W97 m) (h106 : W106 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL161 (r93 m) h54 h32 h38 h28 (Seeds.swap_last h97) h158)
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL157 (r3805 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h32) (Seeds.swap_last h58) h38 (Seeds.swap_last h106))
    (fun h59 => ctx.cL0 (r3611 m) (Seeds.swap_first h32) h59 h38)

theorem t4712 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h38 : W38 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r425 m) h97 h103)
    (fun h104 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => t4711 ctx m h16 h28 h32 h38 h47 h97 h106 h158)
    (fun h107 => ctx.cL20 (r4371 m) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_first h107) h28)

theorem t4713 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h39 : W39 m) (h47 : W47 m) (h97 : W97 m) (h106 : W106 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL294 (r93 m) h54 h32 h39 h28 (Seeds.swap_last h97) (Seeds.swap_first h106))
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL295 (r3805 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h32) (Seeds.swap_last h56) (Seeds.swap_last (Seeds.swap_first h97)) h39 (Seeds.swap_last h106))
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL296 (r3805 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h32) (Seeds.swap_last h58) (Seeds.swap_last (Seeds.swap_first h97)) h39)
    (fun h59 => ctx.cL297 (r981 m) h39 (Seeds.swap_last h28) h32 (Seeds.swap_last (Seeds.swap_first h59)) h106 h97)

theorem t4714 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h39 : W39 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r425 m) h97 h103)
    (fun h104 => ctx.cL290 (r2941 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h32) (Seeds.swap_first h39))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => t4713 ctx m h16 h28 h32 h39 h47 h97 h106 h158)
    (fun h107 => ctx.cL20 (r981 m) h39 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h107)))

theorem t4715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h40 : W40 m) (h47 : W47 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch8 m
    (fun h48 => ctx.cL161 (r789 m) (Seeds.swap_first h48) h28 h40 h32 (Seeds.swap_last h158) h97)
    (fun h49 => ctx.cL25 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) h49)
    (fun h50 => ctx.cL44 (r1 m) h0 h7 h28 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1329 m) h40 h52)
    (fun h53 => ctx.cL0 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) h40)

theorem t4716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => t4712 ctx m h7 h16 h28 h32 h38 h47 h65 h97 h123 h158)
    (fun h39 => t4714 ctx m h7 h16 h28 h32 h39 h47 h65 h97 h123 h158)
    (fun h40 => t4715 ctx m h0 h7 h16 h28 h32 h40 h47 h97 h123 h138 h158)
    (fun h41 => ctx.cL291 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h32) h41)

theorem t4717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h21 : W21 m) (h32 : W32 m) (h75 : W75 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h159 : W159 m) (h164 : W164 m) (h181 : W181 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h133 => ctx.cL0 (r937 m) (Seeds.swap_last h21) h133 (Seeds.swap_last h75))
    (fun h134 => ctx.cL1 (r1377 m) (Seeds.swap_last h134) h164)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL298 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h16) h136 h131 h32)
    (fun h137 => ctx.cL167 (r1863 m) h181 (Seeds.swap_last h123) (Seeds.swap_first h138) (Seeds.swap_last h131) (Seeds.swap_last h137) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h164))

theorem t4718 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h66 : W66 m) (h75 : W75 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h159 : W159 m) (h164 : W164 m) (h181 : W181 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL248 (r1 m) h0 h7 h20 h28 h75 h123)
    (fun h21 => t4717 ctx m h0 h16 h21 h32 h75 h123 h131 h138 h159 h164 h181)
    (fun h22 => ctx.cL299 (r1480 m) (Seeds.swap_first h66) h75 h0 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h22)) (Seeds.swap_last h131) (Seeds.swap_last h32))
    (fun h23 => ctx.cL127 (r127 m) h7 h0 h23 h28 h123 (Seeds.swap_last h164))

theorem t4719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h66 : W66 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h159 : W159 m) (h164 : W164 m) (h181 : W181 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL206 (r1 m) h0 h7 h28 h73 h123 h164)
    (fun h74 => ctx.cL88 (r1 m) h0 h7 h28 h74 h123)
    (fun h75 => t4718 ctx m h0 h7 h16 h28 h32 h66 h75 h123 h131 h138 h159 h164 h181)
    (fun h76 => ctx.cL256 (r1 m) h0 h7 h28 h76 h123 h164)
    (fun h77 => ctx.cL89 (r1 m) h0 h7 h28 h77 h123)

theorem t4720 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h39 : W39 m) (h47 : W47 m) (h97 : W97 m) (h104 : W104 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch8 m
    (fun h48 => ctx.cL105 (r1091 m) h28 (Seeds.swap_first h48) (Seeds.swap_last h47) h39 h32 (Seeds.swap_last h104) (Seeds.swap_first h97))
    (fun h49 => ctx.cL25 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) h49)
    (fun h50 => ctx.cL1 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h104))
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL258 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_last h104) (Seeds.swap_last h52) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h53 => ctx.cL251 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last h104) h53 (Seeds.swap_last h32))

theorem t4721 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h97 : W97 m) (h104 : W104 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) (h167 : W167 m) : False :=
  branch6 m
    (fun h36 => ctx.cL257 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h167) (Seeds.swap_first h97) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h36))
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h39 => t4720 ctx m h7 h16 h28 h32 h39 h47 h97 h104 h138 h159)
    (fun h40 => ctx.cL20 (r4381 m) (Seeds.swap_first h104) (Seeds.swap_first h40) (Seeds.swap_first h28))
    (fun h41 => ctx.cL259 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h32) h41)

theorem t4722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) (h167 : W167 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r425 m) h97 h103)
    (fun h104 => t4721 ctx m h7 h16 h28 h32 h47 h97 h104 h123 h138 h159 h167)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL204 (r1 m) h0 h7 h28 h106 h123 h167)
    (fun h107 => ctx.cL1 (r3553 m) (Seeds.swap_last h107) (Seeds.swap_last h167))

theorem t4723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h159 : W159 m) (h181 : W181 m) : False :=
  branch27 m
    (fun h162 => ctx.cL253 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) h162 (Seeds.swap_last h47) (Seeds.swap_first h97) h32)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => t4719 ctx m h0 h7 h16 h28 h32 h66 h123 h131 h138 h159 h164 h181)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => t4722 ctx m h0 h7 h16 h28 h32 h47 h65 h97 h123 h138 h159 h167)

theorem t4724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL0 (r1623 m) (Seeds.swap_first h138) h123 h156)
    (fun h157 => ctx.cL0 (r1167 m) (Seeds.swap_last h157) h138 (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h158 => t4716 ctx m h0 h7 h16 h28 h32 h47 h65 h97 h123 h138 h158)
    (fun h159 => t4723 ctx m h0 h7 h16 h28 h32 h47 h65 h66 h97 h123 h131 h138 h159 h181)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL20 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)

theorem t4725 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h23 : W23 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h97 : W97 m) (h138 : W138 m) (h158 : W158 m) (h172 : W172 m) : False :=
  branch8 m
    (fun h48 => ctx.cL278 (r1035 m) (Seeds.swap_last h33) h158 h172 (Seeds.swap_last h28) (Seeds.swap_first h48) h97)
    (fun h49 => ctx.cL25 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) h49)
    (fun h50 => ctx.cL302 (r1035 m) (Seeds.swap_last h33) h158 h172 (Seeds.swap_last (Seeds.swap_first h47)) h50 h97)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL279 (r1035 m) (Seeds.swap_last h33) h158 h172 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) h52 h97)
    (fun h53 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t4726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h66 : W66 m) (h97 : W97 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h172 : W172 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL280 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h20 h172)
    (fun h21 => ctx.cL300 (r2353 m) (Seeds.swap_last (Seeds.swap_first h33)) h131 h172 (Seeds.swap_last (Seeds.swap_first h0)) h16 h21)
    (fun h22 => ctx.cL301 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h22 h172 h66)
    (fun h23 => t4725 ctx m h7 h16 h23 h28 h33 h47 h97 h138 h158 h172)

theorem t4727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h97 : W97 m) (h123 : W123 m) (h158 : W158 m) (h162 : W162 m) (h173 : W173 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL133 (r3805 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h37))
    (fun h38 => ctx.cL303 (r1261 m) h158 (Seeds.swap_last h33) h173 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h28) h38 (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL304 (r1026 m) h162 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last h40) (Seeds.swap_last (Seeds.swap_first h0)) h7)
    (fun h41 => ctx.cL305 (r1026 m) h162 (Seeds.swap_last h28) (Seeds.swap_first h123) (Seeds.swap_last h41) (Seeds.swap_last (Seeds.swap_first h0)) h7)

theorem t4728 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h158 : W158 m) (h165 : W165 m) (h173 : W173 m) (h181 : W181 m) : False :=
  branch29 m
    (fun h174 => ctx.cL306 (r1737 m) (Seeds.swap_last h123) h181 (Seeds.swap_last h131) h165 (Seeds.swap_last h173) (Seeds.swap_first h174))
    (fun h175 => ctx.cL1 (r1289 m) (Seeds.swap_last h158) h175)
    (fun h176 => ctx.cL307 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) h176 (Seeds.swap_first h165) (Seeds.swap_first h33) (Seeds.swap_last h173))
    (fun h177 => ctx.cL18 (r3287 m) (Seeds.swap_first h165) h177 h131)
    (fun h178 => ctx.cL308 (r4107 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h178) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h33) (Seeds.swap_first h28) (Seeds.swap_first h165))
    (fun h179 => ctx.cL1 (r4241 m) h173 h179)

theorem t4729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h158 : W158 m) (h173 : W173 m) (h181 : W181 m) : False :=
  branch27 m
    (fun h162 => t4727 ctx m h0 h7 h28 h33 h47 h97 h123 h158 h162 h173)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL0 (r3785 m) (Seeds.swap_first h158) h173 h164)
    (fun h165 => t4728 ctx m h28 h33 h47 h97 h123 h131 h158 h165 h173 h181)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => ctx.cL20 (r3785 m) (Seeds.swap_first h158) h173 h167)

theorem t4730 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1 (r1037 m) (Seeds.swap_last h33) h168)
    (fun h169 => ctx.cL1 (r1265 m) h158 h169)
    (fun h170 => ctx.cL276 (r1035 m) (Seeds.swap_last h33) h158 h170 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) h97)
    (fun h171 => ctx.cL1 (r2675 m) h131 h171)
    (fun h172 => t4726 ctx m h0 h7 h16 h28 h33 h47 h66 h97 h131 h138 h158 h172)
    (fun h173 => t4729 ctx m h0 h7 h28 h33 h47 h97 h123 h131 h158 h173 h181)

theorem t4731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h53 : W53 m) (h97 : W97 m) (h159 : W159 m) (h164 : W164 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL309 (r2965 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 (Seeds.swap_first h28) h53 (Seeds.swap_last h164) h37)
    (fun h38 => ctx.cL310 (r4525 m) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h38) (Seeds.swap_first h159) (Seeds.swap_last h47) h33)
    (fun h39 => ctx.cL1 (r977 m) h33 h39)
    (fun h40 => ctx.cL0 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) h40)
    (fun h41 => ctx.cL20 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) (Seeds.swap_last h41))

theorem t4732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) (h164 : W164 m) : False :=
  branch8 m
    (fun h48 => ctx.cL172 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h164) (Seeds.swap_last h47) (Seeds.swap_first h48) (Seeds.swap_first h97) h33)
    (fun h49 => ctx.cL25 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) h49)
    (fun h50 => ctx.cL44 (r1 m) h0 h7 h28 h50 h123)
    (fun h51 => ctx.cL1 (r1091 m) h28 h51)
    (fun h52 => ctx.cL1 (r1395 m) (Seeds.swap_last h52) (Seeds.swap_last h164))
    (fun h53 => t4731 ctx m h0 h28 h33 h47 h53 h97 h159 h164)

theorem t4733 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h159 : W159 m) (h167 : W167 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r425 m) h97 h103)
    (fun h104 => ctx.cL311 (r3363 m) h47 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h104) h167 (Seeds.swap_last h33))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL312 (r3363 m) h47 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h106) h167 (Seeds.swap_last h33))
    (fun h107 => ctx.cL1 (r3553 m) (Seeds.swap_last h107) (Seeds.swap_last h167))

theorem t4734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch27 m
    (fun h162 => ctx.ct4603 m h0 h7 h28 h66 h123 h162)
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => t4732 ctx m h0 h7 h16 h28 h33 h47 h97 h123 h138 h159 h164)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => ctx.cL128 (r1 m) h0 h7 h28 h123 h166)
    (fun h167 => t4733 ctx m h7 h33 h47 h65 h97 h123 h159 h167)

theorem t4735 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL0 (r1623 m) (Seeds.swap_first h138) h123 h156)
    (fun h157 => ctx.cL0 (r1167 m) (Seeds.swap_last h157) h138 (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h158 => t4730 ctx m h0 h7 h16 h28 h33 h47 h66 h97 h123 h131 h138 h158 h181)
    (fun h159 => t4734 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h97 h123 h138 h159)
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL1 (r3387 m) (Seeds.swap_last h47) h161)

theorem t4736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => ctx.cL0 (r759 m) (Seeds.swap_first h30) h28 h97)
    (fun h31 => ctx.cL156 m h0 h7 h16 h31 h47 h65 h66)
    (fun h32 => t4724 ctx m h0 h7 h16 h28 h32 h47 h65 h66 h97 h123 h131 h138 h181)
    (fun h33 => t4735 ctx m h0 h7 h16 h28 h33 h47 h65 h66 h97 h123 h131 h138 h181)
    (fun h34 => ctx.cL0 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_last h47) h34)
    (fun h35 => ctx.cL20 (r3009 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t4737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1737 m) (Seeds.swap_last h123) h180)
    (fun h181 => t4736 ctx m h0 h7 h16 h28 h47 h65 h66 h97 h123 h131 h138 h181)
    (fun h182 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)
    (fun h185 => ctx.cL20 (r3445 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h66)))

theorem t4738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => t4737 ctx m h0 h7 h16 h28 h47 h65 h66 h82 h97 h123 h131 h138)
    (fun h139 => ctx.cL174 m h0 h7 h16 h28 h47 h65 h66 h139)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL175 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h141) (Seeds.swap_first h65) h16 h66)
    (fun h142 => ctx.cL0 (r2433 m) (Seeds.swap_first h123) (Seeds.swap_last h131) h142)
    (fun h143 => ctx.cL20 (r2433 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t4739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL0 (r157 m) h66 h0 (Seeds.swap_first h126))
    (fun h127 => ctx.cL154 (r156 m) h66 h0 h65 (Seeds.swap_first h16) (Seeds.swap_first h47) (Seeds.swap_first h127))
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL155 m h0 h7 h16 h28 h47 h65 h130)
    (fun h131 => t4738 ctx m h0 h7 h16 h28 h47 h65 h66 h82 h97 h123 h131)

theorem t4740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL153 m h0 h7 h16 h28 h66 h82 h96)
    (fun h97 => t4739 ctx m h0 h7 h16 h28 h47 h65 h66 h82 h97 h123)
    (fun h98 => ctx.cL176 m h0 h7 h16 h28 h47 h65 h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r2529 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => ctx.cL1 (r3363 m) h47 h101)

theorem t4741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL150 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h47 (Seeds.swap_first h28) (Seeds.swap_first h16) h0)
    (fun h80 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h81 => ctx.cL152 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h82 => t4740 ctx m h0 h7 h16 h28 h47 h65 h66 h82 h123)
    (fun h83 => ctx.cL1 (r3361 m) h47 h83)

theorem t4742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => t4741 ctx m h0 h7 h16 h28 h47 h65 h66 h123)
    (fun h67 => ctx.cL177 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_first h65) h16 (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL178 m h0 h7 h16 h28 h47 h69 h123)
    (fun h70 => ctx.cL179 (r126 m) h7 h0 h70 h47 h123)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t4743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL90 m h0 h7 h14 h28 h47 h123)
    (fun h15 => t4710 ctx m h0 h7 h15 h28 h47 h65 h123)
    (fun h16 => t4742 ctx m h0 h7 h16 h28 h47 h65 h123)
    (fun h17 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t4744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => ctx.ct4586 m h0 h7 h28 h42 h65 h123)
    (fun h43 => ctx.ct4602 m h0 h7 h28 h43 h65 h123)
    (fun h44 => ctx.cL44 m h0 h7 h28 h44 h123)
    (fun h45 => ctx.cL1 (r1089 m) h28 h45)
    (fun h46 => ctx.ct4654 m h0 h7 h28 h46 h65 h123)
    (fun h47 => t4743 ctx m h0 h7 h28 h47 h65 h123)

theorem K77 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h123 : W123 m) : False :=
  t4744 ctx m h0 h7 h28 h65 h123

theorem t4745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => K77 ctx m h0 h7 h28 h65 h123)

theorem L329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) : False :=
  t4745 ctx m h0 h7 h28 h123

theorem t4746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => L329 ctx (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h44)
    (fun h16 => L329 ctx (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h139) h7)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h139 : W139 m) : False :=
  t4746 ctx m h0 h7 h44 h139

theorem t4747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h62 : W62 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => ctx.cL15 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) h161 h130 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h123 => ctx.cL20 (r1712 m) h123 (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h62 : W62 m) (h130 : W130 m) (h161 : W161 m) : False :=
  t4747 ctx m h0 h62 h130 h161

theorem t4748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.six4 (r1860 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) h42 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66) h0)
    (fun h121 => Seeds.five36 (r4134 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h121) (Seeds.swap_first h0))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit60 (r627 m) h82 h123 (Seeds.swap_first h160))
    (fun h124 => ctx.cL11 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => Seeds.unit66 (r243 m) h82 h160 h125 h64)

theorem t4749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL124 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h31 h7 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last h61))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h64 => t4748 ctx m h0 h7 h16 h42 h64 h66 h82 h130 h139 h160)
    (fun h65 => Seeds.six49 (r3432 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t4750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.six4 (r1860 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) h42 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66) h0)
    (fun h121 => Seeds.five36 (r4134 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h121) (Seeds.swap_first h0))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit60 (r627 m) h82 h123 (Seeds.swap_first h160))
    (fun h124 => ctx.cL11 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => ctx.cL12 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t4751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five3 (r794 m) h7 h25 (Seeds.swap_first h160) (Seeds.swap_first h82))
    (fun h26 => t4750 ctx m h0 h7 h16 h26 h42 h66 h82 h130 h143 h160)
    (fun h27 => Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h28 => ctx.cL104 (r782 m) (Seeds.swap_first h42) h28 h7 h31 h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h160))
    (fun h29 => Seeds.unit59 (r2262 m) (Seeds.swap_last h143) (Seeds.swap_first h31) (Seeds.swap_last h130) h29 h66)

theorem t4752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t4749 ctx m h0 h7 h16 h31 h42 h66 h82 h130 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL82 (r252 m) h31 (Seeds.swap_last h0) h66 h16 h160 h141)
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => t4751 ctx m h0 h7 h16 h31 h42 h66 h82 h130 h143 h160)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨K77 ctx, L329 ctx, L342 ctx, L573 ctx, t4752 ctx⟩

end SevenDirections.Checked.B59
