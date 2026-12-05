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

/-! Conditional deductions for the seven-point chord proof, block 80. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B79

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL181 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W138 m → W182 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL180 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W46 m → W138 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL199 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W142 m → False
  cL63 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W100 m → W180 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL598 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W127 m → False
  cL465 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W128 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL687 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W139 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL681 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W158 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL544 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W141 m → W185 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL334 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W181 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL585 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W126 m → W159 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  cL486 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W160 m → False
  cL519 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W83 m → W126 m → False
  cL376 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W121 m → W142 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL678 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W80 m → W127 m → False
  cL527 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W67 m → W125 m → False
  cL616 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W127 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL679 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W158 m → W182 m → False
  cL711 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W82 m → W161 m → False
  ct6242 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W63 m → W67 m → W120 m → W129 m → False
  ct6245 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W65 m → W67 m → W97 m → W120 m → W129 m → False
  ct6247 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W65 m → W67 m → W120 m → W129 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL606 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W161 m → False
  cL602 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W184 m → False
  ct6259 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W44 m → W97 m → False
  cL664 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → W120 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL533 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W142 m → W184 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  cL398 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W120 m → W128 m → False
  cL364 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W160 m → False
  cL361 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W97 m → W127 m → False
  cL653 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W158 m → W185 m → False
  ct6326 : ∀ m : Model G, W0 m → W7 m → W28 m → W31 m → W68 m → W100 m → W128 m → W156 m → False

theorem t6248 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.ct6245 m h0 h7 h14 h28 h35 h65 h67 h97 h120 h129)
    (fun h15 => ctx.ct6247 m h0 h7 h15 h28 h35 h65 h67 h120 h129)
    (fun h16 => ctx.cL672 m h0 h7 h16 h28 h35 h65)
    (fun h17 => ctx.cL329 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t6249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t6248 ctx m h0 h7 h28 h35 h65 h67 h97 h120 h129)
    (fun h98 => ctx.cL93 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h28) (Seeds.swap_last h0) h65)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t6250 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h67 : W67 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.ct6242 m h0 h7 h28 h35 h63 h67 h120 h129)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6249 ctx m h0 h7 h28 h35 h65 h67 h120 h129)

theorem t6251 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h67 : W67 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6250 ctx m h0 h7 h28 h35 h67 h120 h129)
    (fun h130 => Seeds.unit61 (r684 m) h35 (Seeds.swap_last h0) h67 (Seeds.swap_last h130) (Seeds.swap_last h120))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L604 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h67 : W67 m) (h120 : W120 m) : False :=
  t6251 ctx m h0 h7 h28 h35 h67 h120

theorem t6252 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h121 : W121 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL585 (r26 m) (Seeds.swap_last h0) h31 h28 h15 h121 h142)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL622 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 h44 (Seeds.swap_first h161))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL246 m h0 h7 h28 h35 h44 h65)

theorem t6253 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL68 m h0 h7 h28 h65 h120 h161)
    (fun h121 => t6252 ctx m h0 h7 h15 h28 h44 h65 h121 h142 h161)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five0 (r1982 m) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t6253 ctx m h0 h7 h15 h28 h44 h65 h142 h161)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t6255 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t6254 ctx m h0 h7 h15 h28 h44 h65 h161)
    (fun h16 => ctx.cL140 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_first h161) h7 (Seeds.swap_first h65))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h161 : W161 m) : False :=
  t6255 ctx m h0 h7 h28 h44 h65 h161

theorem t6256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL59 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h0) (Seeds.swap_last h142))
    (fun h121 => ctx.cL573 (r128 m) h7 h44 h121 (Seeds.swap_first h184))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL199 m h0 h7 h16 h28 h65 h124 h142)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6257 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.five36 (r722 m) h15 h28 h142 h65 h184)
    (fun h16 => t6256 ctx m h0 h7 h16 h28 h44 h65 h142 h184)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t6258 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t6257 ctx m h0 h7 h28 h44 h65 h142 h184)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h184 : W184 m) : False :=
  t6258 ctx m h0 h7 h28 h44 h65 h184

theorem t6259 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))

theorem t6260 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL422 m h0 h7 h16 h44 h81 h120)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t6261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) (h120 : W120 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t6259 ctx m h0 h7 h15 h28 h44 h97)
    (fun h16 => t6260 ctx m h0 h7 h16 h28 h44 h97 h120)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h97 : W97 m) (h120 : W120 m) : False :=
  t6261 ctx m h0 h7 h28 h44 h97 h120

theorem t6262 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h79 : W79 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.five13 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h7) (Seeds.swap_last h15))
    (fun h141 => ctx.cL681 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 h141 (Seeds.swap_first h7) h79 h28)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.five37 (r728 m) h15 h33 h143 h130 (Seeds.swap_first h65))

theorem t6263 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h79 : W79 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL396 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h79 h130 (Seeds.swap_last h158))
    (fun h159 => Seeds.five35 (r728 m) h15 h28 h130 (Seeds.swap_first h159) (Seeds.swap_first h184))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => t6262 ctx m h0 h7 h15 h28 h33 h65 h79 h130 h161)

theorem t6264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h79 : W79 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five13 (r2714 m) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h32 => ctx.cL8 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h32 h130)
    (fun h33 => t6263 ctx m h0 h7 h15 h28 h33 h65 h79 h130 h184)
    (fun h34 => ctx.cL498 (r722 m) (Seeds.swap_first h0) h15 h34 h28 h130 h65)
    (fun h35 => ctx.cL63 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) h0 (Seeds.swap_first h35) h130)

theorem t6265 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6264 ctx m h0 h7 h15 h28 h65 h79 h130 h184)
    (fun h80 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))

theorem t6266 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => ctx.cL672 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))

theorem t6267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h124 : W124 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL180 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h130 (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last h28))
    (fun h139 => t6266 ctx m h0 h7 h16 h28 h65 h139 h184)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t6268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL187 m h0 h7 h16 h28 h65 h120 h130)
    (fun h121 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t6267 ctx m h0 h7 h16 h28 h65 h124 h130 h184)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6269 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h15 => t6265 ctx m h0 h7 h15 h28 h65 h130 h184)
    (fun h16 => t6268 ctx m h0 h7 h16 h28 h65 h130 h184)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h130 : W130 m) (h184 : W184 m) : False :=
  t6269 ctx m h0 h7 h28 h65 h130 h184

theorem t6270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h43 => ctx.cL3 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => L602 ctx m h0 h7 h28 h44 h65 h184)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL14 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h142))
    (fun h47 => ctx.cL6 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_first h65))

theorem L533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h142 : W142 m) (h184 : W184 m) : False :=
  t6270 ctx m h0 h7 h28 h65 h142 h184

theorem t6271 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL519 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h65))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => ctx.cL525 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last h98) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t6272 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t6271 ctx m h7 h28 h42 h65 h79 h161 h184)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => L606 ctx m h0 h7 h28 h44 h65 h161)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6273 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h79 : W79 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL68 m h0 h7 h28 h65 h120 h161)
    (fun h121 => t6272 ctx m h0 h7 h28 h65 h79 h121 h161 h184)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL527 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_first h79) (Seeds.swap_last h0))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6274 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit74 (r2851 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h126) (Seeds.swap_last h161) (Seeds.swap_first h16))
    (fun h127 => ctx.cL329 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit107 (r1410 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) h16 h28 h129)
    (fun h130 => L394 ctx m h0 h7 h28 h65 h130 h184)
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t6275 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL68 m h0 h7 h28 h65 h120 h161)
    (fun h121 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t6274 ctx m h0 h7 h16 h28 h65 h81 h124 h161 h184)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6276 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL143 (r3396 m) h161 (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h43 => ctx.cL274 (r992 m) h121 h126 h161 (Seeds.swap_last h17) (Seeds.swap_first h43) (Seeds.swap_first h67))
    (fun h44 => L606 ctx m h0 h7 h28 h44 h65 h161)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6277 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h121 : W121 m) (h126 : W126 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t6276 ctx m h0 h7 h17 h28 h65 h67 h81 h121 h126 h161 h184)
    (fun h68 => Seeds.five0 (r1286 m) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t6278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h121 : W121 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => t6277 ctx m h0 h7 h17 h28 h65 h81 h121 h126 h161 h184)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h129 => ctx.cL29 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h161 (Seeds.swap_first h129) (Seeds.swap_first h65) (Seeds.swap_last h184))
    (fun h130 => L394 ctx m h0 h7 h28 h65 h130 h184)
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t6279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL68 m h0 h7 h28 h65 h120 h161)
    (fun h121 => t6278 ctx m h0 h7 h17 h28 h65 h81 h121 h161 h184)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t6280 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => t6275 ctx m h0 h7 h16 h28 h65 h81 h161 h184)
    (fun h17 => t6279 ctx m h0 h7 h17 h28 h65 h81 h161 h184)

theorem t6281 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6273 ctx m h0 h7 h28 h65 h79 h161 h184)
    (fun h80 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => t6280 ctx m h0 h7 h28 h65 h81 h161 h184)
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))

theorem L344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h161 : W161 m) (h184 : W184 m) : False :=
  t6281 ctx m h0 h7 h28 h65 h161 h184

theorem t6282 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL329 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_last h128))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => ctx.cL387 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h128) h120 h7)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL329 (r3984 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h69 : W69 m) (h120 : W120 m) (h128 : W128 m) : False :=
  t6282 ctx m h0 h7 h28 h69 h120 h128

theorem t6283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.six7 (r368 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h15 (Seeds.swap_last h7) (Seeds.swap_last h0) h42 h32)
    (fun h43 => ctx.cL659 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h120) (Seeds.swap_first h70))
    (fun h44 => ctx.cL36 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h160 h44)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL591 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h120))
    (fun h47 => ctx.cL93 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h127 (Seeds.swap_last (Seeds.swap_first h47)) h32 h28)

theorem t6284 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL544 (r126 m) h7 h0 (Seeds.swap_last h14) h70 h127 h160)
    (fun h15 => t6283 ctx m h0 h7 h15 h28 h32 h70 h120 h127 h160)
    (fun h16 => ctx.cL186 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h70))
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t6285 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => t6284 ctx m h0 h7 h28 h32 h70 h120 h127 h160)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t6286 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.six67 (r3180 m) (Seeds.swap_last h160) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL704 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL150 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h139 (Seeds.swap_last h16) h185 (Seeds.swap_last h70))

theorem t6287 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t6286 ctx m h0 h7 h16 h28 h32 h70 h120 h129 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => ctx.cL14 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h160 h142)
    (fun h143 => ctx.cL143 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_last h7) h143 h32 (Seeds.swap_first h129))

theorem t6288 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h16 => t6287 ctx m h0 h7 h16 h28 h32 h70 h120 h129 h160)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t6289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL73 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h160 h120 (Seeds.swap_last (Seeds.swap_first h70)) h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL265 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h129)) h120 (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit80 (r1127 m) h129 (Seeds.swap_first h14) h185 (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_last h28))

theorem t6290 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6289 ctx m h0 h7 h14 h28 h33 h70 h120 h129 h160)
    (fun h15 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h16 => ctx.cL673 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h16 h120 h70)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t6291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => t6288 ctx m h0 h7 h28 h32 h70 h120 h129 h160)
    (fun h33 => t6290 ctx m h0 h7 h28 h33 h70 h120 h129 h160)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t6292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t6285 ctx m h0 h7 h28 h70 h120 h127 h160)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t6291 ctx m h0 h7 h28 h70 h120 h129 h160)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem L364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h120 : W120 m) (h160 : W160 m) : False :=
  t6292 ctx m h0 h7 h28 h70 h120 h160

theorem t6293 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL92 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_first h31) (Seeds.swap_last h124) (Seeds.swap_last h71) (Seeds.swap_first h97) (Seeds.swap_first h61))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL321 (r26 m) (Seeds.swap_last h0) h31 h28 h14 h71 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL511 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0) h65 (Seeds.swap_last h124))

theorem t6294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t6293 ctx m h0 h7 h14 h28 h31 h71 h97 h124 h127 h160)
    (fun h15 => Seeds.six49 (r3414 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit111 (r4301 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h0))

theorem t6295 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h71 : W71 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => ctx.cL181 (r1622 m) (Seeds.swap_first h138) h124 h127 h161 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h139 => Seeds.six14 (r3326 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h97) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h140 => ctx.cL329 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_last h127) (Seeds.swap_first h124))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL163 (r126 m) h7 h0 h71 h142 h127)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t6296 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t6295 ctx m h0 h7 h28 h42 h71 h97 h124 h127 h161)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL598 m h0 h7 h44 h71 h127)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => L398 ctx (r4116 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h124))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6297 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL143 (r3968 m) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_first h158) (Seeds.swap_last h0) (Seeds.swap_last h124))
    (fun h159 => Seeds.unit6 (r410 m) h97 h31 (Seeds.swap_first h159))
    (fun h160 => t6294 ctx m h0 h7 h28 h31 h71 h97 h124 h127 h160)
    (fun h161 => t6296 ctx m h0 h7 h28 h71 h97 h124 h127 h161)

theorem t6298 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t6297 ctx m h0 h7 h28 h31 h71 h97 h124 h127)
    (fun h125 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)

theorem t6299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h71 : W71 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL376 (r3648 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h0) h65)
    (fun h181 => ctx.cL679 (r852 m) h15 (Seeds.swap_first h0) h127 (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h181) (Seeds.swap_last h97))
    (fun h182 => ctx.cL329 (r998 m) h127 h120 h159 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))

theorem t6300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h71 : W71 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL687 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h158 (Seeds.swap_last h28) (Seeds.swap_last h65))
    (fun h159 => t6299 ctx m h0 h7 h15 h28 h32 h65 h71 h97 h120 h127 h159)
    (fun h160 => ctx.cL711 (r998 m) h127 h120 h160 (Seeds.swap_last h15) (Seeds.swap_first h7) (Seeds.swap_first h97))
    (fun h161 => Seeds.unit6 (r434 m) (Seeds.swap_last h97) h32 h161)

theorem t6301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL225 (r126 m) h7 h0 h61 h71 h28 h32)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL525 (r3648 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_last h0) (Seeds.swap_first h63) h120)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6300 ctx m h0 h7 h15 h28 h32 h65 h71 h97 h120 h127)

theorem t6302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => ctx.cL714 (r86 m) (Seeds.swap_last h42) h32 h15 h28 (Seeds.swap_last h97) (Seeds.swap_first h124))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL598 m h0 h7 h44 h71 h127)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL486 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last h127) (Seeds.swap_first h71) (Seeds.swap_first h124))
    (fun h47 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t6303 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t6301 ctx m h0 h7 h15 h28 h32 h71 h97 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t6302 ctx m h0 h7 h15 h28 h32 h71 h97 h124 h127)
    (fun h125 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)

theorem t6304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h71 : W71 m) (h83 : W83 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit72 (r634 m) h71 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h127) h7 (Seeds.swap_last h32))
    (fun h139 => Seeds.five0 (r2534 m) h71 (Seeds.swap_last (Seeds.swap_first h127)) h83 (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.six11 (r2942 m) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h97) (Seeds.swap_first h28) h42)
    (fun h141 => Seeds.six10 (r1616 m) (Seeds.swap_last h28) (Seeds.swap_last h17) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h0) (Seeds.swap_first h97) h141 (Seeds.swap_first h42) (Seeds.swap_first h7))
    (fun h142 => ctx.cL163 (r126 m) h7 h0 h71 h142 h127)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t6305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => t6304 ctx m h0 h7 h17 h28 h32 h42 h71 h83 h97 h120 h127)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL598 m h0 h7 h44 h71 h127)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL56 (r3966 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h46) h65 h7)
    (fun h47 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t6306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t6305 ctx m h0 h7 h17 h28 h32 h65 h71 h83 h97 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL237 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last h17) (Seeds.swap_last h32))
    (fun h125 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)

theorem t6307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h83 : W83 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL225 (r126 m) h7 h0 h61 h71 h28 h32)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL14 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last h83) (Seeds.swap_last h71))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6306 ctx m h0 h7 h17 h28 h32 h65 h71 h83 h97 h127)

theorem t6308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => ctx.cL218 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_first h71) (Seeds.swap_last h7) (Seeds.swap_first h28) h0)
    (fun h81 => ctx.cL331 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h127 (Seeds.swap_last h97) h32)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t6307 ctx m h0 h7 h17 h28 h32 h71 h83 h97 h127)

theorem t6309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h71 : W71 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t6303 ctx m h0 h7 h15 h28 h32 h71 h97 h127)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => t6308 ctx m h0 h7 h17 h28 h32 h71 h97 h127)

theorem t6310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h97 : W97 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6298 ctx m h0 h7 h28 h31 h71 h97 h127)
    (fun h32 => t6309 ctx m h0 h7 h28 h32 h71 h97 h127)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h97 : W97 m) (h127 : W127 m) : False :=
  t6310 ctx m h0 h7 h28 h71 h97 h127

theorem t6311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL681 m h0 h7 h14 h31 h71 h158)
    (fun h15 => ctx.cL678 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t6312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five21 (r1256 m) h158 h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => ctx.cL20 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h81 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h82 => t6311 ctx m h0 h7 h31 h71 h82 h158 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five36 (r32 m) h31 h7 h71 (Seeds.swap_first h124) (Seeds.swap_last h185))
    (fun h125 => t6312 ctx m h0 h7 h31 h61 h71 h125 h158 h185)

theorem t6314 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h71 : W71 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6313 ctx m h0 h7 h28 h31 h61 h71 h158 h185)
    (fun h32 => ctx.cL225 (r126 m) h7 h0 h61 h71 h28 h32)
    (fun h33 => ctx.cL86 (r1034 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h28) h7 h71 (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t6315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL321 (r170 m) (Seeds.swap_last h7) h79 h63 (Seeds.swap_last h14) h47 (Seeds.swap_first h28))
    (fun h15 => ctx.cL334 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h79 (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h158))
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t6316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h96 : W96 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL5 (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h158) h96 h71)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL237 m h0 h7 h28 h44 h158 h185)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => t6315 ctx m h0 h7 h28 h47 h63 h71 h79 h158)

theorem t6317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h71 : W71 m) (h79 : W79 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t6316 ctx m h0 h7 h28 h63 h71 h79 h96 h158 h185)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t6318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h71 : W71 m) (h80 : W80 m) (h96 : W96 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL5 (r1088 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h158) h96 h71)
    (fun h43 => ctx.cL616 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h158) (Seeds.swap_last h43))
    (fun h44 => ctx.cL237 m h0 h7 h28 h44 h158 h185)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL114 (r126 m) h7 h0 h63 h80 h71 h47)

theorem t6319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h71 : W71 m) (h80 : W80 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t6318 ctx m h0 h7 h28 h63 h71 h80 h96 h158 h185)
    (fun h97 => ctx.cL218 (r560 m) (Seeds.swap_last h80) (Seeds.swap_last h97) (Seeds.swap_first h71) (Seeds.swap_last h7) (Seeds.swap_first h28) h0)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t6320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h71 : W71 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t6317 ctx m h0 h7 h28 h63 h71 h79 h158 h185)
    (fun h80 => t6319 ctx m h0 h7 h28 h63 h71 h80 h158 h185)
    (fun h81 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h82 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6314 ctx m h0 h7 h28 h61 h71 h158 h185)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t6320 ctx m h0 h7 h28 h63 h71 h158 h185)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit6 (r3434 m) (Seeds.swap_last h185) (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem L653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h158 : W158 m) (h185 : W185 m) : False :=
  t6321 ctx m h0 h7 h28 h71 h158 h185

theorem t6322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h141 => ctx.cL451 (r1256 m) (Seeds.swap_last h128) (Seeds.swap_last h156) h141 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h142 => ctx.cL465 (r3878 m) (Seeds.swap_first h142) (Seeds.swap_first h128) (Seeds.swap_first h68) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h7))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t6323 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h181 => ctx.cL408 (r1256 m) (Seeds.swap_last h128) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) (Seeds.swap_last h181))
    (fun h182 => ctx.cL414 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h182) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h183 => ctx.cL408 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h68 (Seeds.swap_first h183) h47)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit60 (r600 m) h28 h128 h185)

theorem t6324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h43 => ctx.cL20 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h44 => t6322 ctx m h0 h7 h15 h44 h68 h100 h128 h156)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => t6323 ctx m h7 h15 h28 h31 h47 h68 h100 h128 h156)

theorem t6325 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42))
    (fun h43 => ctx.cL20 (r2364 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t6326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t6324 ctx m h0 h7 h15 h28 h31 h68 h100 h128 h156)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => t6325 ctx m h7 h17 h28 h31 h100 h156)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L604 ctx, L606 ctx, L602 ctx, t6259 ctx, L664 ctx, L394 ctx, L533 ctx, L344 ctx, L398 ctx, L364 ctx, L361 ctx, L653 ctx, t6326 ctx⟩

end SevenDirections.Checked.B79
