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

/-! Conditional deductions for the seven-point chord proof, block 34. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B33

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL183 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W100 m → W156 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  ct2637 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W99 m → W182 m → False
  ct2638 : ∀ m : Model G, W7 m → W17 m → W26 m → W31 m → W99 m → W121 m → W128 m → W160 m → W182 m → False
  ct2639 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W63 m → W68 m → W99 m → W121 m → W128 m → W160 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False

theorem t2640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h63 : W63 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.five36 (r1524 m) h17 h63 (Seeds.swap_first h128) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.ct2639 m h0 h7 h17 h26 h63 h68 h99 h121 h128 h160 h182)
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t2641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL251 (r926 m) (Seeds.swap_last h138) h128 h121 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h182))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => Seeds.six72 (r4130 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h17))
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t2642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six25 (r1082 m) (Seeds.swap_first h26) (Seeds.swap_first h99) (Seeds.swap_last h157) h31 (Seeds.swap_first h42) (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL89 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h68) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h82 => ctx.cL66 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h99) h0 (Seeds.swap_last h7))
    (fun h83 => t2641 ctx m h0 h7 h17 h26 h64 h68 h83 h121 h128 h157 h182)

theorem t2643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five7 (r2234 m) h35 h99 (Seeds.swap_first h17) (Seeds.swap_last h79) h7)
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL89 (r2004 m) (Seeds.swap_last h182) (Seeds.swap_last h81) (Seeds.swap_first h68) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h82 => ctx.cL66 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h99) h0 (Seeds.swap_last h7))
    (fun h83 => t2641 ctx m h0 h7 h17 h26 h64 h68 h83 h121 h128 h157 h182)

theorem t2644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2642 ctx m h0 h7 h17 h26 h31 h42 h64 h68 h99 h121 h128 h157 h182)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit6 (r1130 m) h157 h33 (Seeds.swap_first h99))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => t2643 ctx m h0 h7 h17 h26 h35 h64 h68 h99 h121 h128 h157 h182)

theorem t2645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t2644 ctx m h0 h7 h17 h26 h42 h64 h68 h99 h121 h128 h157 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit73 (r3845 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h46) (Seeds.swap_first h7) h121 h26)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct2638 m h7 h17 h26 h31 h99 h121 h128 h160 h182)
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t2647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t2645 ctx m h0 h7 h17 h26 h64 h68 h99 h121 h128 h157 h182)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t2646 ctx m h0 h7 h17 h26 h68 h99 h121 h128 h160 h182)
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t2648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h121 : W121 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2640 ctx m h0 h7 h17 h26 h63 h68 h99 h121 h128 h182)
    (fun h64 => t2647 ctx m h0 h7 h17 h26 h64 h68 h99 h121 h128 h182)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t2649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h128 : W128 m) (h141 : W141 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six7 (r1616 m) (Seeds.swap_first h68) (Seeds.swap_first h26) (Seeds.swap_first h79) (Seeds.swap_first h7) (Seeds.swap_last h64) h141 (Seeds.swap_last h182))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit66 (r25 m) h81 h157 (Seeds.swap_last h128) h17)
    (fun h82 => ctx.cL66 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h99) h0 (Seeds.swap_last h7))
    (fun h83 => Seeds.six72 (r4130 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h17))

theorem t2650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => t2649 ctx m h0 h7 h17 h26 h64 h68 h99 h128 h141 h157 h182)
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => ctx.cL4 (r3926 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)))

theorem t2651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h128 : W128 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1639 m) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h157) (Seeds.swap_last h125))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.five36 (r1524 m) h17 h63 (Seeds.swap_first h128) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h64 => t2650 ctx m h0 h7 h17 h26 h42 h64 h68 h99 h125 h128 h157 h182)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t2652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL12 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_last h99) (Seeds.swap_first h42))
    (fun h157 => t2651 ctx m h0 h7 h17 h26 h42 h68 h99 h125 h128 h157 h182)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.five13 (r1224 m) h128 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h160) h26 (Seeds.swap_last h99))
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t2653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h45 : W45 m) (h68 : W68 m) (h99 : W99 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL16 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h99 h45 (Seeds.swap_first h17))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.cL15 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45) (Seeds.swap_first h17))

theorem t2654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h45 : W45 m) (h68 : W68 m) (h99 : W99 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1010 m) h156 h45 h99)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t2653 ctx m h0 h7 h17 h45 h68 h99 h160 h182)
    (fun h161 => Seeds.unit60 (r2041 m) h68 h26 (Seeds.swap_first h161))

theorem t2655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h125 : W125 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t2652 ctx m h0 h7 h17 h26 h42 h68 h99 h125 h128 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t2654 ctx m h0 h7 h17 h26 h45 h68 h99 h182)
    (fun h46 => Seeds.six49 (r3984 m) h7 h125 (Seeds.swap_first h182) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h99))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h128 : W128 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.five0 (r1280 m) (Seeds.swap_last h120) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68))
    (fun h121 => t2648 ctx m h0 h7 h17 h26 h68 h99 h121 h128 h182)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t2655 ctx m h0 h7 h17 h26 h68 h99 h125 h128 h182)

theorem t2657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t2656 ctx m h0 h7 h17 h26 h68 h99 h128 h182)
    (fun h129 => ctx.cL145 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_last h99) h0)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => ctx.ct2637 m h0 h7 h15 h26 h68 h99 h182)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => t2657 ctx m h0 h7 h17 h26 h68 h99 h182)

theorem L236 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h99 : W99 m) (h182 : W182 m) : False :=
  t2658 ctx m h0 h7 h26 h68 h99 h182

theorem t2659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h157 : W157 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL179 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h126))
    (fun h127 => ctx.cL20 (r1040 m) (Seeds.swap_last h127) h157 h181)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cL20 (r1976 m) (Seeds.swap_last h130) (Seeds.swap_last h181) (Seeds.swap_last h157))
    (fun h131 => ctx.cL164 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_last h125) (Seeds.swap_last h131))

theorem t2660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six5 (r396 m) (Seeds.swap_last (Seeds.swap_first h125)) h26 h69 (Seeds.swap_last h31) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL152 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h14))
    (fun h34 => Seeds.six66 (r84 m) h0 (Seeds.swap_last h61) h69 (Seeds.swap_last h98) h34 h14 (Seeds.swap_first h130))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t2661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2660 ctx m h0 h7 h14 h26 h61 h69 h98 h125 h130 h160)
    (fun h15 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h16 => ctx.cL243 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125) (Seeds.swap_last h26))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t2662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL179 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h126))
    (fun h127 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t2661 ctx m h0 h7 h26 h61 h69 h98 h125 h130 h160)
    (fun h131 => ctx.cL164 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_last h125) (Seeds.swap_last h131))

theorem t2663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL61 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_first h181) (Seeds.swap_first h156))
    (fun h157 => t2659 ctx m h0 h7 h26 h61 h69 h98 h125 h157 h181)
    (fun h158 => ctx.cL20 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t2662 ctx m h0 h7 h26 h61 h69 h98 h125 h160 h181)
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t2664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h98 : W98 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL247 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last (Seeds.swap_first h0)) h138 (Seeds.swap_first h7))
    (fun h157 => ctx.cL165 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h61)) h7)
    (fun h158 => ctx.cL20 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t2665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six5 (r396 m) (Seeds.swap_last (Seeds.swap_first h125)) h26 h69 (Seeds.swap_last h31) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h34 => ctx.cL47 (r170 m) (Seeds.swap_last h7) h79 h61 h34 (Seeds.swap_first h138))
    (fun h35 => t2664 ctx m h0 h7 h26 h35 h61 h98 h125 h138)

theorem t2666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t2665 ctx m h0 h7 h26 h61 h69 h79 h98 h125 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL143 (r2412 m) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_last h125) h79 (Seeds.swap_first h140))
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL164 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_first h125) h143)

theorem t2667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2666 ctx m h0 h7 h26 h61 h69 h79 h98 h125 h185)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL254 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_last h125) h81)
    (fun h82 => ctx.cL197 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_last h125) h82)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => t2663 ctx m h0 h7 h26 h61 h69 h98 h125 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => t2667 ctx m h0 h7 h26 h61 h69 h98 h125 h185)

theorem t2669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit61 (r2072 m) h184 (Seeds.swap_last h64) h69 h98 (Seeds.swap_first h26))
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2668 ctx m h0 h7 h26 h61 h69 h98 h125)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t2669 ctx m h0 h7 h26 h64 h69 h98 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L173 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h69 : W69 m) (h98 : W98 m) (h125 : W125 m) : False :=
  t2670 ctx m h0 h7 h26 h69 h98 h125

theorem t2671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL300 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h71) (Seeds.swap_last h42) h7 h26)
    (fun h15 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t2672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.five32 (r504 m) (Seeds.swap_last h66) (Seeds.swap_first h82) h26 (Seeds.swap_first h160) (Seeds.swap_last h125))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => L173 ctx m h0 h7 h26 h69 h98 h125)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => t2671 ctx m h0 h7 h26 h42 h61 h71 h82 h125)

theorem t2673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => ctx.cL8 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r1639 m) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h157) (Seeds.swap_last h125))
    (fun h158 => ctx.cL20 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t2672 ctx m h0 h7 h26 h42 h61 h82 h98 h125 h160)
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t2674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => t2673 ctx m h0 h7 h26 h42 h61 h82 h98 h125)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => L173 ctx (r126 m) h7 h0 h61 h45 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => ctx.cL258 m h0 h7 h26 h47 h82 h125)

theorem t2675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2674 ctx m h0 h7 h26 h61 h82 h98 h125)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL6 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_last h0))
    (fun h64 => ctx.cL258 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h98) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h98 : W98 m) (h125 : W125 m) : False :=
  t2675 ctx m h0 h7 h26 h82 h98 h125

theorem t2676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => L311 ctx m h0 h7 h26 h82 h98 h125)
    (fun h99 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.five2 (r144 m) h61 h7 h82 h100)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL247 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_first h0))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) h61)
    (fun h185 => t2676 ctx m h0 h7 h26 h61 h69 h82 h125 h185)

theorem t2678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h71 : W71 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL300 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h71) (Seeds.swap_last h42) h7 h26)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL203 m h0 h7 h14 h33 h45 h126)
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => ctx.cL258 m h0 h7 h26 h47 h82 h125)

theorem t2679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h71 : W71 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL47 (r26 m) (Seeds.swap_last h0) h31 h26 h82 h126)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t2678 ctx m h0 h7 h14 h26 h33 h71 h82 h125 h126)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t2680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t2677 ctx m h0 h7 h26 h61 h69 h82 h125 h126)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => t2679 ctx m h0 h7 h14 h26 h71 h82 h125 h126)

theorem t2681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2680 ctx m h0 h7 h14 h26 h61 h82 h125 h126)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL24 (r126 m) h7 h0 h63 h82 (Seeds.swap_first h126))
    (fun h64 => ctx.cL147 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_last h14))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL247 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_first h0))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL165 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h42))

theorem t2683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t2682 ctx m h0 h7 h16 h26 h42 h61 h69 h82 h125 h126)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL247 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_first h0))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit107 (r610 m) h126 h125 (Seeds.swap_last h67) (Seeds.swap_last h42) h64)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t2684 ctx m h0 h7 h16 h26 h64 h69 h82 h125 h126)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2683 ctx m h0 h7 h16 h26 h42 h61 h82 h125 h126)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL24 (r126 m) h7 h0 h63 h82 (Seeds.swap_first h126))
    (fun h64 => t2685 ctx m h0 h7 h16 h26 h42 h64 h82 h125 h126)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => t2686 ctx m h0 h7 h16 h26 h42 h82 h125 h126)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => ctx.cL258 m h0 h7 h26 h47 h82 h125)

theorem t2688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2687 ctx m h0 h7 h16 h26 h82 h125 h126 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit72 (r3500 m) (Seeds.swap_last (Seeds.swap_first h82)) h0 (Seeds.swap_first h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => ctx.cL160 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h125)) h0)

theorem t2689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2681 ctx m h0 h7 h14 h26 h82 h125 h126)
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t2688 ctx m h0 h7 h16 h26 h82 h125 h126)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem L266 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h82 : W82 m) (h125 : W125 m) (h126 : W126 m) : False :=
  t2689 ctx m h0 h7 h26 h82 h125 h126

theorem t2690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h70 : W70 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL179 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h126))
    (fun h127 => ctx.cL165 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h7) (Seeds.swap_last h26))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit66 (r255 m) (Seeds.swap_first h83) h125 (Seeds.swap_first h129) (Seeds.swap_first h70))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h70 : W70 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2690 ctx m h0 h7 h14 h26 h70 h83 h98 h125 h181)
    (fun h15 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h16 => ctx.cL74 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_first h16) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t2692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit52 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => L173 ctx m h0 h7 h26 h69 h98 h125)
    (fun h70 => t2691 ctx m h0 h7 h26 h61 h70 h83 h98 h125 h181)
    (fun h71 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t2693 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit107 (r2835 m) h83 h42 (Seeds.swap_first h67) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL197 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h125) h34)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2694 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h139 => Seeds.five36 (r2184 m) (Seeds.swap_first h63) h35 h181 h16 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t2695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h156 : W156 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL243 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14))
    (fun h15 => Seeds.six28 (r2642 m) (Seeds.swap_last h15) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h83) h35 (Seeds.swap_last h26))
    (fun h16 => t2694 ctx m h7 h16 h35 h63 h83 h98 h156 h181)
    (fun h17 => ctx.cL89 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) h181 (Seeds.swap_first h17))

theorem t2696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h157 : W157 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL179 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h126))
    (fun h127 => Seeds.six8 (r888 m) (Seeds.swap_last h98) h127 (Seeds.swap_last h63) (Seeds.swap_last h83) h181 (Seeds.swap_first h0))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL20 (r1760 m) (Seeds.swap_last h129) h181 h157)
    (fun h130 => ctx.cL20 (r1976 m) (Seeds.swap_last h130) (Seeds.swap_last h181) (Seeds.swap_last h157))
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => t2695 ctx m h0 h7 h26 h35 h63 h67 h83 h98 h125 h156 h181)
    (fun h157 => t2696 ctx m h0 h7 h63 h83 h98 h125 h157 h181)
    (fun h158 => ctx.cL20 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t2698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five13 (r2162 m) (Seeds.swap_first h31) (Seeds.swap_first h63) h98 h181 (Seeds.swap_first h83))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => ctx.cL158 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h33) (Seeds.swap_last h26) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h34 => t2693 ctx m h7 h26 h34 h67 h83 h98 h125)
    (fun h35 => t2697 ctx m h0 h7 h26 h35 h63 h67 h83 h98 h125 h181)

theorem t2699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h63 : W63 m) (h70 : W70 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL179 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h126))
    (fun h127 => Seeds.six8 (r888 m) (Seeds.swap_last h98) h127 (Seeds.swap_last h63) (Seeds.swap_last h83) h181 (Seeds.swap_first h0))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit66 (r255 m) (Seeds.swap_first h83) h125 (Seeds.swap_first h129) (Seeds.swap_first h70))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit52 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => t2698 ctx m h0 h7 h26 h63 h67 h83 h98 h125 h181)
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => L173 ctx m h0 h7 h26 h69 h98 h125)
    (fun h70 => t2699 ctx m h0 h7 h63 h70 h83 h98 h125 h181)
    (fun h71 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t2701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2692 ctx m h0 h7 h26 h61 h83 h98 h125 h181)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2700 ctx m h0 h7 h26 h63 h83 h98 h125 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL225 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_last h184) (Seeds.swap_first h98) h126 (Seeds.swap_first h31))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL277 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h130 => ctx.cL143 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_first h130) h7 (Seeds.swap_first h125))
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2703 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six74 (r3774 m) (Seeds.swap_first h7) (Seeds.swap_first h63) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h14) h125 (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h15 => Seeds.six82 (r728 m) (Seeds.swap_last h98) (Seeds.swap_first h184) (Seeds.swap_first h125) h156 h15 h26 h63)
    (fun h16 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h17 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t2704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2702 ctx m h0 h7 h26 h31 h46 h83 h98 h125 h156 h184)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t2703 ctx m h0 h7 h26 h35 h63 h83 h98 h125 h156 h184)

theorem t2705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.five2 (r3968 m) (Seeds.swap_first h98) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit61 (r641 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_last h26) (Seeds.swap_first h156) (Seeds.swap_first h184))
    (fun h46 => t2704 ctx m h0 h7 h26 h46 h63 h83 h98 h125 h156 h184)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six75 (r252 m) (Seeds.swap_first h83) (Seeds.swap_last h26) h31 (Seeds.swap_last h0) h157 h98 (Seeds.swap_first h63) h141)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL130 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h83) (Seeds.swap_last h34))
    (fun h35 => Seeds.six66 (r1082 m) (Seeds.swap_last h157) h127 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0) (Seeds.swap_first h26) (Seeds.swap_first h42) (Seeds.swap_last h98))

theorem t2707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t2706 ctx m h0 h26 h42 h63 h83 h98 h125 h127 h141 h157)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL197 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) (Seeds.swap_first h141) (Seeds.swap_first h26) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit59 (r1664 m) h98 (Seeds.swap_first h138) h184 (Seeds.swap_first h7) h127)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => ctx.cL11 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_last h184) (Seeds.swap_first h98) (Seeds.swap_last h140))
    (fun h141 => t2707 ctx m h0 h26 h63 h83 h98 h125 h127 h141 h157)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t2709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL45 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_first h126))
    (fun h127 => t2708 ctx m h0 h7 h26 h63 h83 h98 h125 h127 h157 h184)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.six49 (r900 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h63) (Seeds.swap_first h0) (Seeds.swap_last h157) (Seeds.swap_last h83) h129)
    (fun h130 => ctx.cL143 (r1686 m) h63 h0 (Seeds.swap_last h130) h98 (Seeds.swap_first h157))
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => t2705 ctx m h0 h7 h26 h63 h83 h98 h125 h156 h184)
    (fun h157 => t2709 ctx m h0 h7 h26 h63 h83 h98 h125 h157 h184)
    (fun h158 => ctx.cL20 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t2711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h125 : W125 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL276 m h0 h7 h14 h26 h64 h125)
    (fun h15 => Seeds.six82 (r1950 m) (Seeds.swap_first h98) h26 (Seeds.swap_last h125) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h184) (Seeds.swap_last h157))
    (fun h16 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h17 => Seeds.five21 (r1926 m) h17 h0 h64 (Seeds.swap_first h98) (Seeds.swap_last h157))

theorem t2712 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => t2711 ctx m h0 h7 h26 h64 h98 h125 h157 h184)
    (fun h158 => ctx.cL20 (r410 m) (Seeds.swap_last h26) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit6 (r554 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h161))

theorem t2713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2710 ctx m h0 h7 h26 h63 h83 h98 h125 h184)
    (fun h64 => t2712 ctx m h0 h7 h26 h64 h98 h125 h184)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => ctx.cL165 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h26)) h0)
    (fun h181 => t2701 ctx m h0 h7 h26 h83 h98 h125 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t2713 ctx m h0 h7 h26 h83 h98 h125 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h83 : W83 m) (h98 : W98 m) (h125 : W125 m) : False :=
  t2714 ctx m h0 h7 h26 h83 h98 h125

theorem t2715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit100 (r2275 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h156)) h125 h14)
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => ctx.cL20 (r2654 m) h100 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => L266 ctx m h0 h7 h26 h82 h125 h126)
    (fun h83 => L311 ctx (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h100 (Seeds.swap_first h126) (Seeds.swap_first h156) h83)

theorem t2716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2715 ctx m h0 h7 h14 h26 h34 h61 h69 h100 h125 h126 h156)
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit72 (r4280 m) (Seeds.swap_last h126) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t2717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six5 (r396 m) (Seeds.swap_last (Seeds.swap_first h125)) h26 h69 (Seeds.swap_last h31) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h32 => ctx.cL183 m h0 h7 h26 h32 h100 h156)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => t2716 ctx m h0 h7 h26 h34 h61 h69 h100 h125 h126 h156)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2718 (ctx : Inputs G) (m : Model G) (h70 : W70 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r872 m) h126 h156 h180)
    (fun h181 => ctx.cL20 (r1046 m) (Seeds.swap_last h156) h126 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit61 (r1327 m) h125 h126 (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h185)) h70)

theorem t2719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t2717 ctx m h0 h7 h26 h61 h69 h100 h125 h126 h156)
    (fun h70 => t2718 ctx m h70 h100 h125 h126 h156)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t2720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h100 : W100 m) (h125 : W125 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2719 ctx m h0 h7 h26 h61 h100 h125 h126 h156)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL142 m h0 h7 h26 h63 h100 h156)
    (fun h64 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h100 : W100 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t2720 ctx m h0 h7 h26 h100 h125 h126 h156)

theorem L86 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h100 : W100 m) (h126 : W126 m) (h156 : W156 m) : False :=
  t2721 ctx m h0 h7 h26 h100 h126 h156

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L236 ctx, L173 ctx, L311 ctx, L266 ctx, L312 ctx, L86 ctx⟩

end SevenDirections.Checked.B33
