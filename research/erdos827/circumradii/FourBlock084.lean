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

/-! Conditional deductions for the seven-point chord proof, block 85. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B84

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL81 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W45 m → W67 m → W130 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL267 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W80 m → W126 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL272 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W121 m → W139 m → False
  cL169 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → W130 m → W140 m → False
  cL95 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W127 m → W138 m → W182 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL174 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W66 m → W139 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL428 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W120 m → W158 m → False
  cL526 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W130 m → W185 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL664 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → W120 m → False
  cL545 : ∀ m : Model G, W0 m → W7 m → W29 m → W100 m → W120 m → W128 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL693 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W70 m → W83 m → False
  cL472 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W129 m → W138 m → False
  cL343 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W69 m → W82 m → False
  cL609 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W123 m → False
  ct6630 : ∀ m : Model G, W0 m → W8 m → W17 m → W32 m → W46 m → W67 m → W83 m → W97 m → False
  ct6632 : ∀ m : Model G, W0 m → W8 m → W17 m → W32 m → W46 m → W67 m → W83 m → W99 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL612 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W83 m → W129 m → False
  cL427 : ∀ m : Model G, W0 m → W8 m → W17 m → W83 m → W100 m → W139 m → False
  cL658 : ∀ m : Model G, W0 m → W8 m → W29 m → W35 m → W66 m → W124 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  ct6700 : ∀ m : Model G, W0 m → W8 m → W29 m → W60 m → W67 m → W124 m → W185 m → False
  ct6708 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W67 m → W97 m → W124 m → W185 m → False

theorem t6633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.ct6630 m h0 h8 h17 h32 h46 h67 h83 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.ct6632 m h0 h8 h17 h32 h46 h67 h83 h99)
    (fun h100 => ctx.cL687 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_first h17) (Seeds.swap_first h100) (Seeds.swap_first h83) h8)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h67 : W67 m) (h83 : W83 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t6633 ctx m h0 h8 h17 h32 h46 h67 h83)
    (fun h33 => ctx.cL609 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h33) (Seeds.swap_first h83) (Seeds.swap_last h67) h8)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL329 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem L601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h67 : W67 m) (h83 : W83 m) : False :=
  t6634 ctx m h0 h8 h17 h46 h67 h83

theorem t6635 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit60 (r609 m) h46 h120 (Seeds.swap_first h182))
    (fun h183 => ctx.cL300 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h17) (Seeds.swap_first h46))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL267 (r3648 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) h25)

theorem t6636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h97 : W97 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t6635 ctx m h17 h25 h32 h46 h71 h97 h120 h129 h141)
    (fun h121 => ctx.cL297 m h0 h8 h17 h71 h121 h141)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => t6636 ctx m h0 h8 h17 h25 h32 h46 h71 h97 h129 h141)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => ctx.cL693 (r24 m) (Seeds.swap_last h0) h25 h17 h46 h71 h101)

theorem t6638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t6637 ctx m h0 h8 h17 h25 h32 h46 h71 h129 h141)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit60 (r2101 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h28 => ctx.cL545 (r2478 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h17) (Seeds.swap_last h141))
    (fun h29 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t6639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h71 : W71 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL472 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h126) h8 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h127 => ctx.cL333 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0) (Seeds.swap_last h141) (Seeds.swap_first h46))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => t6638 ctx m h0 h8 h17 h32 h46 h71 h129 h141)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t6640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h33 : W33 m) (h46 : W46 m) (h71 : W71 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => ctx.cL321 (r1922 m) h17 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h141) (Seeds.swap_last h8) h0)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL623 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h8 h46 h141 h80)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL671 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h33) (Seeds.swap_first h46))

theorem t6641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h33 : W33 m) (h46 : W46 m) (h71 : W71 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => t6640 ctx m h0 h8 h17 h33 h46 h71 h126 h141)
    (fun h127 => ctx.cL333 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0) (Seeds.swap_last h141) (Seeds.swap_first h46))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.five7 (r3036 m) (Seeds.swap_first h141) (Seeds.swap_first h8) h129 (Seeds.swap_first h0) (Seeds.swap_last h33))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t6642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h71 : W71 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL107 (r252 m) h31 (Seeds.swap_last h0) h71 (Seeds.swap_first h17) h46 h141)
    (fun h32 => t6639 ctx m h0 h8 h17 h32 h46 h71 h141)
    (fun h33 => t6641 ctx m h0 h8 h17 h33 h46 h71 h141)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h71 : W71 m) (h141 : W141 m) : False :=
  t6642 ctx m h0 h8 h17 h46 h71 h141

theorem t6643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => ctx.cL648 (r1920 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) h0 (Seeds.swap_first h46))
    (fun h67 => L601 ctx m h0 h8 h17 h46 h67 h83)
    (fun h68 => ctx.cL71 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) h0 (Seeds.swap_last h8))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => L690 ctx m h0 h8 h17 h46 h71 h141)

theorem t6644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h83 : W83 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => ctx.cL424 (r1946 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h0) (Seeds.swap_first h46))
    (fun h139 => ctx.cL141 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h0) (Seeds.swap_last h8))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t6643 ctx m h0 h8 h17 h46 h83 h129 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem L612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h83 : W83 m) (h129 : W129 m) : False :=
  t6644 ctx m h0 h8 h17 h46 h83 h129

theorem t6645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h60 : W60 m) (h83 : W83 m) (h100 : W100 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six73 (r846 m) h139 h100 h181 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h60)) h44 h31)
    (fun h32 => Seeds.five32 (r318 m) (Seeds.swap_last h32) h100 (Seeds.swap_last h8) (Seeds.swap_first h121) (Seeds.swap_last h139))
    (fun h33 => ctx.cL50 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h100) (Seeds.swap_first h17) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h139)) h8)
    (fun h34 => ctx.cL49 (r4086 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t6646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h60 : W60 m) (h83 : W83 m) (h100 : W100 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.five21 (r3852 m) (Seeds.swap_first h17) (Seeds.swap_last h42) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h60)) h121)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t6645 ctx m h0 h8 h17 h44 h60 h83 h100 h121 h139 h181)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit60 (r2066 m) h121 h46 h100)
    (fun h47 => ctx.cL14 m h0 h8 h17 h47)

theorem t6647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h60 : W60 m) (h83 : W83 m) (h100 : W100 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => ctx.cL333 (r2714 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h180)) h60 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h17))
    (fun h181 => t6646 ctx m h0 h8 h17 h60 h83 h100 h121 h139 h181)
    (fun h182 => ctx.cL20 (r4034 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h182) h60)
    (fun h183 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h60 : W60 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h121 => t6647 ctx m h0 h8 h17 h60 h83 h100 h121 h139)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.six62 (r2598 m) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h124 => ctx.cL347 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h100) (Seeds.swap_first h0))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t6649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h27 : W27 m) (h64 : W64 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h42) h100)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL84 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) h83 (Seeds.swap_last h27) (Seeds.swap_last h44) (Seeds.swap_first h139) h17)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL664 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) (Seeds.swap_first h8) (Seeds.swap_last h27) (Seeds.swap_first h0) (Seeds.swap_last h83))
    (fun h47 => ctx.cL14 m h0 h8 h17 h47)

theorem t6650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL650 (r1160 m) (Seeds.swap_last h139) h156 (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL175 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h17) (Seeds.swap_first h29) h0)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL174 (r362 m) h8 h42 (Seeds.swap_first h29) h83 (Seeds.swap_first h100) h17 h0 h161)

theorem t6651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h44 : W44 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL51 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h100) (Seeds.swap_first h17) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h139)) h8)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL50 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_first h100) (Seeds.swap_first h17) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h139)) h8)
    (fun h34 => ctx.cL568 (r4086 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h34) (Seeds.swap_first h29))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t6652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => t6650 ctx m h0 h8 h17 h29 h42 h83 h100 h139)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t6651 ctx m h0 h8 h17 h29 h44 h83 h100 h139)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 m h0 h8 h17 h47)

theorem t6653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h64 : W64 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five36 (r852 m) (Seeds.swap_first h0) h139 h25 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h100))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t6649 ctx m h0 h8 h17 h27 h64 h83 h100 h139)
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => t6652 ctx m h0 h8 h17 h29 h83 h100 h139)

theorem t6654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => t6648 ctx m h0 h8 h17 h60 h83 h100 h139)
    (fun h61 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => ctx.cL14 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => t6653 ctx m h0 h8 h17 h64 h83 h100 h139)
    (fun h65 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem L427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h83 : W83 m) (h100 : W100 m) (h139 : W139 m) : False :=
  t6654 ctx m h0 h8 h17 h83 h100 h139

theorem t6655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h29 : W29 m) (h35 : W35 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL165 (r2546 m) (Seeds.swap_last h29) (Seeds.swap_first h156) h98 (Seeds.swap_last (Seeds.swap_first h139)) h15)
    (fun h140 => ctx.cL617 (r722 m) (Seeds.swap_first h0) h15 h8 (Seeds.swap_last h35) h140 h82)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL289 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h142) h8)
    (fun h143 => Seeds.unit60 (r2113 m) (Seeds.swap_last h143) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t6656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h29 : W29 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL573 (r1634 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h82 => t6655 ctx m h0 h8 h15 h29 h35 h82 h98 h124 h156)
    (fun h83 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t6657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r122 m) h13 h66)
    (fun h14 => Seeds.five0 (r3408 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h35))
    (fun h15 => t6656 ctx m h0 h8 h15 h29 h35 h66 h98 h124 h156)
    (fun h16 => ctx.cL448 m h0 h8 h16 h29 h98)
    (fun h17 => ctx.cL36 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) h17 h35)

theorem t6658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => t6657 ctx m h0 h8 h29 h35 h66 h98 h124 h156)
    (fun h157 => ctx.cL140 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h8) (Seeds.swap_last h35) h66)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t6659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h66 : W66 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => t6658 ctx m h0 h8 h29 h35 h66 h98 h124)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem L658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h66 : W66 m) (h124 : W124 m) : False :=
  t6659 ctx m h0 h8 h29 h35 h66 h124

theorem t6660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL623 (r1880 m) (Seeds.swap_last h141) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h183 => ctx.cL329 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h183) (Seeds.swap_last h158))
    (fun h184 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => Seeds.unit52 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 h185 (Seeds.swap_last h158))

theorem t6661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h29 : W29 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL282 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h80) h15)
    (fun h97 => ctx.cL20 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h97) (Seeds.swap_first h66))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL448 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h158) (Seeds.swap_first h141))

theorem t6662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h29 : W29 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t6661 ctx m h0 h15 h29 h35 h63 h66 h80 h130 h141 h158 h183)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL236 (r1992 m) (Seeds.swap_last h82) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h63) h0 (Seeds.swap_first h29))
    (fun h83 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t6663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL591 (r252 m) h31 (Seeds.swap_last h0) h29 h66 (Seeds.swap_first h121) (Seeds.swap_last h183))
    (fun h32 => ctx.cL14 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h130 h32)
    (fun h33 => ctx.cK54 (r722 m) (Seeds.swap_first h0) h15 h33 h130 h66)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t6662 ctx m h0 h8 h15 h29 h35 h63 h66 h130 h141 h158 h183)

theorem t6664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL591 (r518 m) h80 (Seeds.swap_last h66) (Seeds.swap_first h16) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h97 => ctx.cL20 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h97) (Seeds.swap_first h66))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h100) h63)
    (fun h101 => ctx.cL448 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h158) (Seeds.swap_first h141))

theorem t6665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t6664 ctx m h0 h16 h29 h63 h66 h80 h130 h141 h158 h183)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r3564 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h0))
    (fun h83 => Seeds.five2 (r54 m) h8 (Seeds.swap_last h0) h16 h83)

theorem t6666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h14 => ctx.cL3 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => t6663 ctx m h0 h8 h15 h29 h63 h66 h121 h130 h141 h158 h183)
    (fun h16 => t6665 ctx m h0 h8 h16 h29 h63 h66 h130 h141 h158 h183)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t6667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.five13 (r290 m) h96 (Seeds.swap_last h0) h71 h15 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h97 => Seeds.six52 (r2 m) h121 h29 h97 h183 h0 h8 h31)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => ctx.cL448 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h158) (Seeds.swap_first h141))

theorem t6668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6667 ctx m h0 h8 h15 h29 h31 h63 h71 h121 h130 h141 h158 h183)
    (fun h32 => ctx.cL14 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h130 h32)
    (fun h33 => ctx.cL597 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h141) (Seeds.swap_last h8))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t6669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h71 : W71 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h14 => ctx.cL3 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => t6668 ctx m h0 h8 h15 h29 h63 h71 h121 h130 h141 h158 h183)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t6670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => t6666 ctx m h0 h8 h29 h63 h66 h121 h130 h141 h158 h183)
    (fun h67 => Seeds.unit60 (r1339 m) h8 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t6669 ctx m h0 h8 h29 h63 h71 h121 h130 h141 h158 h183)

theorem t6671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h70 : W70 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL333 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_last h70) (Seeds.swap_first h96))
    (fun h97 => Seeds.five21 (r3206 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h70) (Seeds.swap_first h0))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL448 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h158) (Seeds.swap_first h141))

theorem t6672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h131 : W131 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => ctx.cL609 (r2312 m) (Seeds.swap_first h121) h131 (Seeds.swap_last (Seeds.swap_first h0)) h183 (Seeds.swap_first h66) h141)
    (fun h67 => Seeds.unit60 (r1339 m) h8 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t6671 ctx m h0 h8 h29 h63 h70 h121 h141 h158)
    (fun h71 => Seeds.unit0 (r2640 m) h71 h131)

theorem t6673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL472 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h141))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => t6670 ctx m h0 h8 h29 h63 h121 h130 h141 h158 h183)
    (fun h131 => t6672 ctx m h0 h8 h29 h63 h121 h131 h141 h158 h183)

theorem t6674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL623 (r1880 m) (Seeds.swap_last h141) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h183 => t6673 ctx m h0 h8 h29 h63 h121 h141 h158 h183)
    (fun h184 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h185 => ctx.cL272 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_first h141))

theorem t6675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => t6660 ctx m h0 h8 h29 h63 h120 h141 h158)
    (fun h121 => t6674 ctx m h0 h8 h29 h63 h121 h141 h158)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L624 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h141 : W141 m) (h158 : W158 m) : False :=
  t6675 ctx m h0 h8 h29 h63 h141 h158

theorem t6676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h128 : W128 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h14 => ctx.cL3 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => Seeds.five36 (r1448 m) (Seeds.swap_first h15) h63 h128 (Seeds.swap_first h29) h161)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => ctx.cL561 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t6677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h141 : W141 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit52 (r998 m) h127 h120 h141 h183)
    (fun h128 => t6676 ctx m h0 h8 h29 h63 h120 h128 h141 h161)
    (fun h129 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => Seeds.six5 (r3408 m) (Seeds.swap_last (Seeds.swap_first h131)) h161 (Seeds.swap_last h63) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t6678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h141 : W141 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL95 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h128 => t6676 ctx m h0 h8 h29 h63 h120 h128 h141 h161)
    (fun h129 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t6679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL623 (r1880 m) (Seeds.swap_last h141) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h183 => t6677 ctx m h0 h8 h29 h63 h120 h141 h161 h183)
    (fun h184 => t6678 ctx m h0 h8 h29 h63 h120 h141 h161 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h141 : W141 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h14 => ctx.cL3 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => Seeds.five36 (r1448 m) (Seeds.swap_first h15) h63 h128 (Seeds.swap_first h29) h161)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => ctx.cL286 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h121) (Seeds.swap_last h68) (Seeds.swap_last h141) h17)

theorem t6681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h128 : W128 m) (h141 : W141 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => Seeds.unit60 (r1339 m) h8 (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h68 => t6680 ctx m h0 h8 h29 h63 h68 h121 h128 h141 h161 h183)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t6682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h141 : W141 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL472 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h141))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => t6681 ctx m h0 h8 h29 h63 h121 h128 h141 h161 h183)
    (fun h129 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => Seeds.unit6 (r1886 m) (Seeds.swap_last h141) (Seeds.swap_last h130) (Seeds.swap_last h161))
    (fun h131 => Seeds.six5 (r3408 m) (Seeds.swap_last (Seeds.swap_first h131)) h161 (Seeds.swap_last h63) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t6683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL623 (r1880 m) (Seeds.swap_last h141) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h183 => t6682 ctx m h0 h8 h29 h63 h121 h141 h161 h183)
    (fun h184 => ctx.cL329 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => t6679 ctx m h0 h8 h29 h63 h120 h141 h161)
    (fun h121 => t6683 ctx m h0 h8 h29 h63 h121 h141 h161)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h141 : W141 m) (h161 : W161 m) : False :=
  t6684 ctx m h0 h8 h29 h63 h141 h161

theorem t6685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h123 : W123 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL218 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last h100) (Seeds.swap_first h8) h138 (Seeds.swap_first h81))
    (fun h139 => L427 ctx (r3036 m) (Seeds.swap_first h139) (Seeds.swap_first h8) (Seeds.swap_last h123) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h0))
    (fun h140 => ctx.cL166 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h81) (Seeds.swap_last h61) (Seeds.swap_first h29) (Seeds.swap_last h140) (Seeds.swap_last h123) h0)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => ctx.cL428 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) h182 (Seeds.swap_first h8) h143)

theorem t6686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL682 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h156) h182)
    (fun h157 => t6685 ctx m h0 h8 h29 h61 h81 h100 h123 h157 h182)
    (fun h158 => ctx.cL14 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => ctx.cL331 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) h0 (Seeds.swap_last h161) (Seeds.swap_first h29))

theorem t6687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h66 : W66 m) (h123 : W123 m) (h156 : W156 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL243 (r2672 m) h131 (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8))

theorem t6688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h101 : W101 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => t6687 ctx m h0 h8 h66 h123 h156 h182)
    (fun h157 => ctx.cL343 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h61) h182 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h157) (Seeds.swap_last h101))
    (fun h158 => ctx.cL14 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r1976 m) h182 h123 (Seeds.swap_first h160))
    (fun h161 => ctx.cL331 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) h0 (Seeds.swap_last h161) (Seeds.swap_first h29))

theorem t6689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t6686 ctx m h0 h8 h29 h61 h81 h100 h123 h182)
    (fun h101 => t6688 ctx m h0 h8 h29 h61 h66 h81 h101 h123 h182)

theorem t6690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.cL52 (r3924 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h42) (Seeds.swap_first h61) (Seeds.swap_first h29))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL169 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h0) (Seeds.swap_first h8) (Seeds.swap_last h44) h83)
    (fun h45 => ctx.cL277 (r3012 m) (Seeds.swap_first h45) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h0))
    (fun h46 => ctx.cL14 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => ctx.cL47 (r158 m) h66 h61 h0 (Seeds.swap_first h47) h182)

theorem t6691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t6690 ctx m h0 h8 h29 h61 h66 h83 h100 h123 h182)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r3924 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h80) (Seeds.swap_first h61))
    (fun h81 => t6689 ctx m h0 h8 h29 h61 h66 h81 h123 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t6691 ctx m h0 h8 h29 h61 h66 h83 h123 h182)

theorem t6693 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.six39 (r998 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h8) (Seeds.swap_first h66) (Seeds.swap_first h80) h182 (Seeds.swap_last h29))
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL460 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last h100) (Seeds.swap_last h123) h66)
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t6694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h66 : W66 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t6693 ctx m h8 h29 h64 h66 h80 h123 h182)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL671 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h83) (Seeds.swap_last h182) h0 (Seeds.swap_first h66))

theorem t6695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h66 : W66 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => t6692 ctx m h0 h8 h29 h61 h66 h123 h182)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t6694 ctx m h0 h8 h29 h64 h66 h123 h182)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h66 : W66 m) (h123 : W123 m) (h182 : W182 m) : False :=
  t6695 ctx m h0 h8 h29 h66 h123 h182

theorem t6696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.six4 (r3060 m) (Seeds.swap_first h124) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h82)) h13 (Seeds.swap_first h8) (Seeds.swap_first h97) (Seeds.swap_last h60))
    (fun h14 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL233 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h124 (Seeds.swap_first h0) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h17 => ctx.cL584 (r152 m) h60 h67 h17 h29 h185)

theorem t6697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t6696 ctx m h0 h8 h29 h60 h67 h82 h97 h124 h138 h185)
    (fun h139 => ctx.cL81 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h8)) h185 (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h0))
    (fun h140 => ctx.cL399 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h185) (Seeds.swap_first h140) (Seeds.swap_last h67) (Seeds.swap_last h124) (Seeds.swap_first h29))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL169 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h0 (Seeds.swap_first h29) (Seeds.swap_last h124) h185 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL49 (r384 m) (Seeds.swap_last h8) (Seeds.swap_last h60) (Seeds.swap_last h80) (Seeds.swap_first h29) h67 (Seeds.swap_first h124))
    (fun h81 => ctx.cL276 (r278 m) h67 h60 (Seeds.swap_last h0) h97 h81 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h82 => t6697 ctx m h0 h8 h29 h60 h67 h82 h97 h124 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL526 (r2 m) h0 h13 h8 h100 h124 (Seeds.swap_first h185))
    (fun h14 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => ctx.cL331 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h16 => ctx.cL347 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 (Seeds.swap_last h0) (Seeds.swap_last h124) (Seeds.swap_first h16))
    (fun h17 => ctx.cL584 (r152 m) h60 h67 h17 h29 h185)

theorem t6700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h67 : W67 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t6698 ctx m h0 h8 h29 h60 h67 h97 h124 h185)
    (fun h98 => Seeds.five2 (r3200 m) h185 (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t6699 ctx m h0 h8 h29 h60 h67 h100 h124 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t6701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => ctx.cL249 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h97 (Seeds.swap_first h63) h29 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL186 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h158 => ctx.cL290 (r1598 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h0) (Seeds.swap_first h185) h158 (Seeds.swap_last h29))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL187 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t6702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => t6701 ctx m h0 h8 h29 h32 h63 h67 h97 h124 h126 h185)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.six74 (r3006 m) (Seeds.swap_first h129) h67 (Seeds.swap_first h97) (Seeds.swap_first h8) (Seeds.swap_first h124) h32 (Seeds.swap_last h185))
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL561 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h29 (Seeds.swap_last h131) (Seeds.swap_last h8))

theorem t6703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL98 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) (Seeds.swap_last h185) (Seeds.swap_first h126) (Seeds.swap_last h8) (Seeds.swap_last (Seeds.swap_first h13)))
    (fun h14 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h17 => ctx.cL36 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) h17 h35)

theorem t6704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h78 : W78 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL360 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) h47 h78 h138 (Seeds.swap_first h35))
    (fun h139 => ctx.cL237 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) h29 (Seeds.swap_last h8) (Seeds.swap_last h139))
    (fun h140 => ctx.cL672 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) h140 (Seeds.swap_first h0))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL659 (r3920 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h0))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t6705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => t6704 ctx m h0 h8 h29 h35 h47 h63 h67 h78 h97 h124 h185)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.six66 (r3362 m) (Seeds.swap_last h185) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h67))
    (fun h81 => Seeds.six52 (r2964 m) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h81) (Seeds.swap_first h29))
    (fun h82 => ctx.cL422 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last h82) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => t6703 ctx m h0 h8 h29 h35 h47 h63 h67 h124 h126 h185)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6705 ctx m h0 h8 h29 h35 h47 h63 h67 h97 h124 h129 h185)
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL561 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h29 (Seeds.swap_last h131) (Seeds.swap_last h8))

theorem t6707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL329 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) h42 h35)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL448 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_last h44) (Seeds.swap_last h63) h185)
    (fun h45 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h46 => ctx.cL20 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h47 => t6706 ctx m h0 h8 h29 h35 h47 h63 h67 h97 h124 h185)

theorem t6708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t6702 ctx m h0 h8 h29 h32 h63 h67 h97 h124 h185)
    (fun h33 => ctx.cL659 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h8 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h34 => ctx.cL672 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h97 (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h35 => t6707 ctx m h0 h8 h29 h35 h63 h67 h97 h124 h185)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L601 ctx, L690 ctx, L612 ctx, L427 ctx, L658 ctx, L624 ctx, L497 ctx, L667 ctx, t6700 ctx, t6708 ctx⟩

end SevenDirections.Checked.B84
