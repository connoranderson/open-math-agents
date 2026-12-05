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

/-! Conditional deductions for the seven-point chord proof, block 62. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B61

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL55 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → W130 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL224 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W47 m → W64 m → W80 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL155 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W130 m → False
  cL129 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → W130 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL473 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W181 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  ct4826 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W31 m → W44 m → W128 m → W142 m → False
  ct4827 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W33 m → W44 m → W68 m → W120 m → W142 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL313 : ∀ m : Model G, W0 m → W7 m → W34 m → W71 m → W180 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  ct4909 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False

theorem t4828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h181 => ctx.cL473 (r2000 m) (Seeds.swap_last h142) (Seeds.swap_last h181) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => ctx.cL365 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) h7 (Seeds.swap_last h183))
    (fun h184 => ctx.ct4827 m h0 h7 h15 h29 h33 h44 h68 h120 h142 h184)
    (fun h185 => ctx.cL20 (r872 m) h120 h128 h185)

theorem t4829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h68 : W68 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch20 m
    (fun h120 => t4828 ctx m h0 h7 h15 h29 h33 h44 h68 h120 h128 h142)
    (fun h121 => ctx.cL210 m h0 h7 h121 h128 h142)
    (fun h122 => ctx.cL263 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last h122) (Seeds.swap_last h68))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL210 (r126 m) h7 h0 h124 h142 h128)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t4830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct4826 m h0 h7 h15 h29 h31 h44 h128 h142)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t4829 ctx m h0 h7 h15 h29 h33 h44 h68 h128 h142)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t4831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.five41 (r1982 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h68) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t4830 ctx m h0 h7 h15 h29 h44 h68 h128 h142)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t4831 ctx m h0 h7 h15 h29 h44 h68 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t4833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t4832 ctx m h0 h7 h15 h29 h44 h68)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h44 : W44 m) (h68 : W68 m) : False :=
  t4833 ctx m h0 h7 h29 h44 h68

theorem t4834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h138 : W138 m) : False :=
  t4834 ctx m h0 h7 h29 h68 h138

theorem t4835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h120 : W120 m) (h128 : W128 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.six26 (r912 m) h142 h120 h128 (Seeds.swap_first h44) (Seeds.swap_last h96) (Seeds.swap_first h184))
    (fun h97 => ctx.cL365 (r722 m) (Seeds.swap_first h0) h15 h33 h142 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => ctx.cL365 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t4836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h69 : W69 m) (h120 : W120 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL473 (r2000 m) (Seeds.swap_last h142) (Seeds.swap_last h181) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL160 (r126 m) h7 h0 h69 h128 (Seeds.swap_first h183))
    (fun h184 => t4835 ctx m h0 h7 h15 h29 h33 h44 h120 h128 h142 h184)
    (fun h185 => ctx.cL20 (r872 m) h120 h128 h185)

theorem t4837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h69 : W69 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch20 m
    (fun h120 => t4836 ctx m h0 h7 h15 h29 h33 h44 h69 h120 h128 h142)
    (fun h121 => ctx.cL210 m h0 h7 h121 h128 h142)
    (fun h122 => ctx.cL66 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h128) h33)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL210 (r126 m) h7 h0 h124 h142 h128)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t4838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h69 : W69 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL254 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_first h69) h44 (Seeds.swap_last h128))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t4837 ctx m h0 h7 h15 h29 h33 h44 h69 h128 h142)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL573 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t4839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => L484 ctx m h0 h7 h29 h44 h68)
    (fun h69 => t4838 ctx m h0 h7 h15 h29 h44 h69 h128 h142)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t4840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t4839 ctx m h0 h7 h15 h29 h44 h128 h142)
    (fun h45 => ctx.cL160 (r3752 m) (Seeds.swap_first h128) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7) (Seeds.swap_last h29))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t4841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t4840 ctx m h0 h7 h15 h29 h128 h142)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h128 : W128 m) (h142 : W142 m) : False :=
  t4841 ctx m h0 h7 h29 h128 h142

theorem t4842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h61 : W61 m) (h79 : W79 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL47 (r170 m) (Seeds.swap_last h7) h79 h61 h34 (Seeds.swap_first h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL276 (r170 m) (Seeds.swap_last h7) h79 h61 (Seeds.swap_last h14) h47 h140)
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t4843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL165 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL103 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_last h7) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t4842 ctx m h0 h7 h14 h34 h47 h61 h79 h98 h185)

theorem t4844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h130 : W130 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL177 (r506 m) (Seeds.swap_last h14) (Seeds.swap_last h79) h69 h0 (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit60 (r601 m) h34 h122 (Seeds.swap_first h185))
    (fun h123 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h125 => ctx.cL233 (r1044 m) (Seeds.swap_last h156) (Seeds.swap_last h34) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h79)))

theorem t4845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL218 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h126) (Seeds.swap_first h100) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t4844 ctx m h0 h7 h14 h34 h61 h69 h79 h100 h130 h156 h185)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t4846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h61 : W61 m) (h79 : W79 m) (h100 : W100 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit61 (r3540 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h159) (Seeds.swap_last h34) h0)
    (fun h27 => ctx.cL300 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h61 h79)
    (fun h28 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem t4847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t4845 ctx m h0 h7 h14 h34 h61 h69 h79 h100 h156 h185)
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t4846 ctx m h0 h7 h34 h61 h79 h100 h159 h185)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t4848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t4843 ctx m h0 h7 h14 h34 h61 h69 h79 h98 h185)
    (fun h99 => ctx.cL14 (r506 m) (Seeds.swap_last h14) (Seeds.swap_last h79) h69 (Seeds.swap_first h99))
    (fun h100 => t4847 ctx m h0 h7 h14 h34 h61 h69 h79 h100 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h34 : W34 m) (h79 : W79 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL121 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => Seeds.six24 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h185)) h160 (Seeds.swap_last h79) (Seeds.swap_first h14) (Seeds.swap_last h34))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t4850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.six46 (r2526 m) (Seeds.swap_last h7) (Seeds.swap_last h130) h47 (Seeds.swap_first h69) (Seeds.swap_first h156) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h25)) h65 (Seeds.swap_last h185))
    (fun h26 => ctx.cL129 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h47)) h26 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h27 => ctx.cL107 m h0 h7 h27 h65 h69 h185)
    (fun h28 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t4851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t4850 ctx m h0 h7 h34 h47 h65 h69 h130 h156 h185)
    (fun h157 => Seeds.unit66 (r1585 m) h79 h157 (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL155 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h14)) h79 (Seeds.swap_first h0) (Seeds.swap_last h159))
    (fun h160 => ctx.cL165 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_last h130) h0 h160 (Seeds.swap_first h47))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t4852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL659 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t4851 ctx m h0 h7 h14 h34 h47 h65 h69 h79 h130 h185)

theorem t4853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL597 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h126) (Seeds.swap_last h79) h65)
    (fun h127 => t4849 ctx m h0 h14 h34 h79 h127 h185)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t4852 ctx m h0 h7 h14 h34 h65 h69 h79 h130 h185)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t4854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h79 : W79 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4848 ctx m h0 h7 h14 h34 h61 h69 h79 h185)
    (fun h62 => Seeds.five3 (r1512 m) h0 h62 (Seeds.swap_first h185) (Seeds.swap_first h34))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))
    (fun h65 => t4853 ctx m h0 h7 h14 h34 h65 h69 h79 h185)

theorem t4855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4854 ctx m h0 h7 h14 h34 h69 h79 h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t4856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h69 : W69 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4855 ctx m h0 h7 h14 h34 h69 h185)
    (fun h15 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL659 (r126 m) h7 h0 h17 h34 h185)

theorem L704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h69 : W69 m) (h185 : W185 m) : False :=
  t4856 ctx m h0 h7 h34 h69 h185

theorem L313 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h71 : W71 m) (h180 : W180 m) : False :=
  Seeds.five34 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last h71) h34

theorem t4857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cL37 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h129 h121 h99)
    (fun h130 => L704 ctx (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t4858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit72 (r4274 m) (Seeds.swap_last h66) (Seeds.swap_first h121) (Seeds.swap_last h0) (Seeds.swap_first h160) (Seeds.swap_first h17))
    (fun h67 => Seeds.six17 (r2480 m) (Seeds.swap_first h121) (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL138 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_last h71) (Seeds.swap_last h99))

theorem t4859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL46 (r992 m) h121 h126 (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_first h26) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t4858 ctx m h0 h7 h17 h34 h42 h63 h99 h121 h129 h160)
    (fun h130 => L704 ctx (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t4860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t4859 ctx m h0 h7 h17 h26 h34 h42 h63 h99 h121 h160)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL66 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h7 (Seeds.swap_last h0))
    (fun h45 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.five2 (r390 m) (Seeds.swap_last h7) (Seeds.swap_last h26) h47 h17)

theorem t4861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h15 => t4857 ctx m h0 h7 h15 h26 h34 h99 h121 h160)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t4860 ctx m h0 h7 h17 h26 h34 h63 h99 h121 h160)

theorem t4862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit72 (r1398 m) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h63) h157 (Seeds.swap_first h0))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t4861 ctx m h0 h7 h26 h34 h63 h99 h121 h160)
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t4863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cL37 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h129 h121 h99)
    (fun h130 => L704 ctx (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.six8 (r2412 m) (Seeds.swap_first h47) (Seeds.swap_first h121) (Seeds.swap_first h15) h79 (Seeds.swap_first h7) (Seeds.swap_last h131))

theorem t4864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4863 ctx m h0 h7 h15 h26 h34 h47 h64 h79 h99 h121 h157)
    (fun h80 => ctx.cL224 m h0 h7 h15 h26 h47 h64 h80)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) (h157 : W157 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h15 => t4864 ctx m h0 h7 h15 h26 h34 h47 h64 h99 h121 h157)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t4866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => ctx.cL276 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h157) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL66 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h7 (Seeds.swap_last h0))
    (fun h45 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t4865 ctx m h0 h7 h26 h34 h47 h64 h99 h121 h157)

theorem t4867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL555 m h0 h7 h26 h34 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL182 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 h121 (Seeds.swap_last h182) (Seeds.swap_last h160))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))

theorem t4868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t4866 ctx m h0 h7 h26 h34 h64 h99 h121 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => t4867 ctx m h0 h7 h26 h34 h64 h99 h121 h160)
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t4869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t4862 ctx m h0 h7 h26 h34 h63 h99 h121)
    (fun h64 => t4868 ctx m h0 h7 h26 h34 h64 h99 h121)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h99 : W99 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t4869 ctx m h0 h7 h26 h34 h99 h121)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem L500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h99 : W99 m) (h121 : W121 m) : False :=
  t4870 ctx m h0 h7 h34 h99 h121

theorem t4871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => ctx.cL365 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h99) h130)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL29 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h64 : W64 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL659 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h43) (Seeds.swap_last h157) h64)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit60 (r624 m) h64 h130 h161)

theorem t4873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL277 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h99 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h130) (Seeds.swap_last h43))
    (fun h62 => ctx.cL365 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h99) h130)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => t4872 ctx m h0 h14 h27 h34 h43 h64 h99 h130)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h43 : W43 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t4871 ctx m h0 h7 h25 h43 h99 h130)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t4873 ctx m h0 h7 h14 h27 h34 h43 h99 h130)
    (fun h28 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t4875 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h61 : W61 m) (h81 : W81 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r1730 m) h180 h81 h99)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL365 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t4876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h81 : W81 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4875 ctx m h7 h14 h34 h61 h81 h99 h130)
    (fun h62 => ctx.cL365 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h99) h130)
    (fun h63 => Seeds.unit6 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h47 : W47 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL300 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) h47 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_last h14) h0)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t4876 ctx m h0 h7 h14 h34 h81 h99 h130)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => t4874 ctx m h0 h7 h14 h34 h43 h99 h130)
    (fun h44 => ctx.cL66 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h7 (Seeds.swap_last h0))
    (fun h45 => ctx.cL20 (r1208 m) h34 (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => t4877 ctx m h0 h7 h14 h34 h47 h99 h130)

theorem t4879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h67 : W67 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2528 m) h99 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h80 => ctx.cL107 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 (Seeds.swap_first h0) h67 (Seeds.swap_first h80) (Seeds.swap_last h99))
    (fun h81 => ctx.cL36 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last h99) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL243 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h99))

theorem t4880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL291 (r722 m) (Seeds.swap_first h0) h15 h34 h130 h66 h99)
    (fun h67 => t4879 ctx m h0 h7 h15 h34 h67 h99 h130)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cK54 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL555 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h99) (Seeds.swap_first h7))

theorem t4881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4878 ctx m h0 h7 h14 h34 h99 h130)
    (fun h15 => t4880 ctx m h0 h7 h15 h34 h99 h130)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h99 : W99 m) (h130 : W130 m) : False :=
  t4881 ctx m h0 h7 h34 h99 h130

theorem t4882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h34))
    (fun h181 => ctx.cL329 (r272 m) h61 h66 h100 h181)
    (fun h182 => ctx.cL93 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t4883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL233 (r1044 m) (Seeds.swap_last h156) (Seeds.swap_last h34) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => ctx.cL547 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h80) h34)
    (fun h81 => ctx.cL342 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_first h81) h14)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t4882 ctx m h0 h7 h34 h45 h61 h66 h83 h100 h125)

theorem t4884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cK55 (r1208 m) h34 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h156) h26 (Seeds.swap_first h100))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t4883 ctx m h0 h7 h14 h26 h34 h45 h61 h66 h100 h125 h156)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL300 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h47) (Seeds.swap_last h66) h0 h61)

theorem t4885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t4884 ctx m h0 h7 h14 h26 h34 h61 h66 h100 h125 h156)
    (fun h15 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.five36 (r2552 m) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h17))

theorem t4886 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h61 : W61 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t4887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => L704 ctx (r3062 m) (Seeds.swap_first h157) (Seeds.swap_first h125) (Seeds.swap_first h42) (Seeds.swap_last h100) (Seeds.swap_first h66))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t4886 ctx m h0 h7 h26 h34 h44 h61 h125)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit72 (r1343 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h61) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h157))

theorem t4888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => t4885 ctx m h0 h7 h26 h34 h61 h66 h100 h125 h156)
    (fun h157 => t4887 ctx m h0 h7 h26 h34 h61 h66 h100 h125 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.five2 (r792 m) h34 (Seeds.swap_first h0) h26 (Seeds.swap_first h161))

theorem t4889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => t4888 ctx m h0 h7 h26 h34 h61 h66 h100 h125)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL172 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h7) (Seeds.swap_last h125))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t4890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4889 ctx m h0 h7 h26 h34 h61 h100 h125)
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h64 => ctx.cL243 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h100) (Seeds.swap_last h34))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t4890 ctx m h0 h7 h26 h34 h100 h125)
    (fun h27 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t4891 ctx m h0 h7 h34 h100 h125

theorem t4892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h62 : W62 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => ctx.cL659 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_first h99) (Seeds.swap_first h71) (Seeds.swap_last h121))
    (fun h122 => ctx.cL165 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) (Seeds.swap_first h7) (Seeds.swap_first h99) (Seeds.swap_last h71))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL659 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h99) (Seeds.swap_last h43) (Seeds.swap_last h124))
    (fun h125 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h62 => t4892 ctx m h0 h7 h27 h32 h43 h62 h71 h80 h99)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL143 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_last h27) (Seeds.swap_first h64) h15 (Seeds.swap_first h71))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4894 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL22 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h71 h99)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => t4893 ctx m h0 h7 h15 h27 h32 h43 h71 h80 h99)
    (fun h28 => t4894 ctx m h0 h7 h28 h71 h80 h99)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t4896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h82 : W82 m) (h99 : W99 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => L500 ctx (r3648 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h71) (Seeds.swap_last h43) (Seeds.swap_last h138) (Seeds.swap_last h0))
    (fun h139 => ctx.cL225 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 (Seeds.swap_last (Seeds.swap_first h71)) h139 h129)
    (fun h140 => ctx.cL107 (r914 m) (Seeds.swap_last h15) h140 (Seeds.swap_first h7) h43 (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.five21 (r2598 m) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h129)) h143 (Seeds.swap_last h7))

theorem t4897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h82 : W82 m) (h99 : W99 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL197 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h82) (Seeds.swap_last h0))
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => t4896 ctx m h0 h7 h15 h32 h43 h71 h82 h99 h129)
    (fun h130 => Seeds.five36 (r1646 m) h130 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t4898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t4895 ctx m h0 h7 h15 h32 h43 h71 h80 h99)
    (fun h81 => ctx.cL20 (r2648 m) h71 (Seeds.swap_last h99) (Seeds.swap_last h81))
    (fun h82 => t4897 ctx m h0 h7 h15 h32 h43 h71 h82 h99)
    (fun h83 => Seeds.unit6 (r2604 m) (Seeds.swap_last h99) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t4899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL22 (r24 m) (Seeds.swap_last h0) h25 h32 h7 h71 h99)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.six11 (r2594 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h0) (Seeds.swap_last h99) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t4900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t4899 ctx m h0 h7 h32 h43 h71 h99 h139 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.six17 (r1008 m) (Seeds.swap_last (Seeds.swap_first h0)) h71 h158 (Seeds.swap_first h43) (Seeds.swap_last h80) h99 h32)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL121 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit6 (r444 m) (Seeds.swap_last h43) (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t4901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch23 m
    (fun h138 => L500 ctx (r3648 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h71) (Seeds.swap_last h43) (Seeds.swap_last h138) (Seeds.swap_last h0))
    (fun h139 => t4900 ctx m h0 h7 h17 h32 h43 h71 h80 h99 h139)
    (fun h140 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.six25 (r1518 m) h80 (Seeds.swap_last h43) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h143)) h17 (Seeds.swap_last h32))

theorem t4902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t4901 ctx m h0 h7 h17 h32 h43 h71 h80 h99)
    (fun h81 => ctx.cL20 (r2648 m) h71 (Seeds.swap_last h99) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit6 (r2604 m) (Seeds.swap_last h99) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t4903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t4898 ctx m h0 h7 h15 h32 h43 h71 h99)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => t4902 ctx m h0 h7 h17 h32 h43 h71 h99)

theorem t4904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h62 : W62 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch23 m
    (fun h138 => ctx.cL278 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_first h99) (Seeds.swap_last h7) h0 h138)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL55 (r168 m) (Seeds.swap_last h7) h62 h0 h71 (Seeds.swap_first h99) (Seeds.swap_last h143))

theorem t4905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL637 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h99 h71 (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h7))
    (fun h62 => t4904 ctx m h0 h7 h43 h62 h71 h80 h99)
    (fun h63 => ctx.cL68 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_last h71) h80 h99 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t4906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last h71) h34)
    (fun h181 => t4905 ctx m h0 h7 h34 h43 h71 h80 h99 h181)
    (fun h182 => Seeds.unit72 (r2051 m) (Seeds.swap_last h71) (Seeds.swap_last h43) h99 (Seeds.swap_last (Seeds.swap_first h7)) h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL186 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h185) (Seeds.swap_first h34) h0)

theorem t4907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL637 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) (Seeds.swap_last h99) h7)
    (fun h15 => ctx.cL240 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h71)) h34 (Seeds.swap_first h99))
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => t4906 ctx m h0 h7 h17 h34 h43 h71 h80 h99)

theorem t4908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t4907 ctx m h0 h7 h34 h43 h71 h80 h99)
    (fun h81 => ctx.cL20 (r2648 m) h71 (Seeds.swap_last h99) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit6 (r2604 m) (Seeds.swap_last h99) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t4909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h71 : W71 m) (h99 : W99 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2522 m) h99 (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h32 => t4903 ctx m h0 h7 h32 h43 h71 h99)
    (fun h33 => ctx.cL20 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h99) h33)
    (fun h34 => t4908 ctx m h0 h7 h34 h43 h71 h99)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L484 ctx, L451 ctx, L506 ctx, L704 ctx, L313 ctx, L500 ctx, L347 ctx, L404 ctx, t4909 ctx⟩

end SevenDirections.Checked.B61
