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

/-! Conditional deductions for the seven-point chord proof, block 35. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B34

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL220 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → W130 m → W180 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL55 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → W130 m → False
  cL183 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W100 m → W156 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL125 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W142 m → W157 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL96 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W69 m → W96 m → False
  cL31 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W126 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  ct2800 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W81 m → W124 m → W126 m → False

theorem t2722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h67 : W67 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => ctx.cL163 (r1958 m) h142 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h67) (Seeds.swap_first h44) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL203 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h126) (Seeds.swap_last h157) (Seeds.swap_first h0))

theorem t2723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h63 : W63 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t2722 ctx m h0 h7 h16 h44 h67 h126 h142 h157)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.six26 (r3876 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h157) (Seeds.swap_first h26) (Seeds.swap_first h0))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h121 : W121 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2723 ctx m h0 h7 h16 h26 h44 h63 h126 h142 h157)
    (fun h64 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h65 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))

theorem t2725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t2724 ctx m h0 h7 h16 h26 h44 h121 h126 h142 h157)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL247 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_first h0))

theorem t2726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => ctx.cL11 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_first h157))
    (fun h181 => t2725 ctx m h0 h7 h16 h26 h44 h126 h142 h157 h181)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => ctx.cL20 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h157) (Seeds.swap_first h126))
    (fun h184 => ctx.cL88 (r1958 m) h142 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h184) (Seeds.swap_first h7) (Seeds.swap_last h157))
    (fun h185 => Seeds.unit52 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h142 (Seeds.swap_first h185) (Seeds.swap_last h157))

theorem t2727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t2726 ctx m h0 h7 h16 h26 h44 h126 h142 h157)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t2728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t2727 ctx m h0 h7 h16 h26 h126 h142 h157)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L125 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h126 : W126 m) (h142 : W142 m) (h157 : W157 m) : False :=
  t2728 ctx m h0 h7 h26 h126 h142 h157

theorem t2729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h34 : W34 m) (h81 : W81 m) (h100 : W100 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.six5 (r806 m) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h142) (Seeds.swap_last h120) h15 h34)
    (fun h67 => ctx.cL55 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h81) h67 (Seeds.swap_first h0) (Seeds.swap_last h156))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t2730 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.five6 (r1260 m) (Seeds.swap_last h156) (Seeds.swap_last h34) (Seeds.swap_first h142) h7 (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.five3 (r26 m) h15 h45 h99 (Seeds.swap_first h129))
    (fun h100 => t2729 ctx m h0 h15 h34 h81 h100 h120 h129 h142 h156)
    (fun h101 => ctx.cL20 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 h34)

theorem t2731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL183 (r1592 m) (Seeds.swap_first h120) h129 h142 (Seeds.swap_first h7) (Seeds.swap_first h79) (Seeds.swap_last h45))
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => t2730 ctx m h0 h7 h15 h26 h34 h45 h81 h120 h129 h142 h156)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t2732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL251 m h0 h7 h26 h34 h44 h120)
    (fun h45 => t2731 ctx m h0 h7 h15 h26 h34 h45 h120 h129 h142 h156)
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t2733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.five13 (r3720 m) (Seeds.swap_first h34) (Seeds.swap_first h142) (Seeds.swap_last h156) (Seeds.swap_last h181) h125)
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL164 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h156)) h142 (Seeds.swap_first h7))
    (fun h185 => Seeds.unit100 (r3697 m) (Seeds.swap_last h15) h26 (Seeds.swap_first h142) (Seeds.swap_first h185) h0)

theorem t2734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t2732 ctx m h0 h7 h15 h26 h34 h120 h129 h142 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t2733 ctx m h0 h7 h15 h26 h34 h125 h129 h142 h156)

theorem t2735 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h99 : W99 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.six1 (r1448 m) h156 (Seeds.swap_first h35) (Seeds.swap_first h15) h63 h142 h129)
    (fun h64 => ctx.cL119 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h142) h156)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t2736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => ctx.cK54 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26) (Seeds.swap_first h44))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => t2735 ctx m h0 h7 h15 h26 h35 h99 h120 h129 h142 h156)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit92 (r4218 m) (Seeds.swap_first h35) h0 h26 (Seeds.swap_last h129) (Seeds.swap_last h15) (Seeds.swap_first h101))

theorem t2737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r1154 m) (Seeds.swap_last h45) h156 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => ctx.cL6 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45) (Seeds.swap_first h142))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit92 (r4218 m) (Seeds.swap_first h35) h0 h26 (Seeds.swap_last h129) (Seeds.swap_last h15) (Seeds.swap_first h101))

theorem t2738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t2736 ctx m h0 h7 h15 h26 h35 h44 h120 h129 h142 h156)
    (fun h45 => t2737 ctx m h0 h7 h15 h26 h35 h45 h129 h142 h156)
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t2739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h125 : W125 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.six1 (r1448 m) h156 (Seeds.swap_first h35) (Seeds.swap_first h15) h63 h142 h129)
    (fun h64 => ctx.cL119 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h142) h156)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t2738 ctx m h0 h7 h15 h26 h35 h120 h129 h142 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t2739 ctx m h0 h7 h15 h26 h35 h125 h129 h142 h156)

theorem t2741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => t2734 ctx m h0 h7 h15 h26 h34 h129 h142 h156)
    (fun h35 => t2740 ctx m h0 h7 h15 h26 h35 h129 h142 h156)

theorem t2742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h79 : W79 m) (h99 : W99 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL61 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_first h181) (Seeds.swap_first h156))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => ctx.cL12 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h79 (Seeds.swap_last h184))
    (fun h185 => ctx.cL147 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0))

theorem t2743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h79 : W79 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.six19 (r86 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h120) h26 (Seeds.swap_last h79) h16 (Seeds.swap_first h63))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)

theorem t2744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h99 : W99 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => t2743 ctx m h0 h7 h16 h26 h63 h79 h156 h184)
    (fun h185 => ctx.cL103 (r3314 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h185) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h63)) h35 (Seeds.swap_last h0))

theorem t2745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r61 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h156 (Seeds.swap_first h35))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit92 (r1365 m) (Seeds.swap_first h0) (Seeds.swap_last h63) (Seeds.swap_last h70) (Seeds.swap_first h26) h125 (Seeds.swap_last h16))

theorem t2746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h79 : W79 m) (h99 : W99 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t2744 ctx m h0 h7 h16 h26 h35 h63 h66 h79 h99 h129 h142 h156)
    (fun h67 => Seeds.unit6 (r2528 m) h99 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t2745 ctx m h0 h7 h16 h26 h35 h63 h70 h156)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h79 : W79 m) (h99 : W99 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2742 ctx m h0 h7 h26 h61 h79 h99 h129 h142 h156)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t2746 ctx m h0 h7 h16 h26 h35 h63 h79 h99 h129 h142 h156)
    (fun h64 => ctx.cL119 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h142) h156)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t2748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h99 : W99 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2747 ctx m h0 h7 h16 h26 h35 h79 h99 h129 h142 h156)
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => Seeds.unit60 (r1348 m) h129 h81 h99)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit66 (r127 m) (Seeds.swap_first h99) h129 h142 h83)

theorem t2749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.five6 (r3756 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h156) (Seeds.swap_last h96) (Seeds.swap_first h7))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => t2748 ctx m h0 h7 h16 h26 h35 h99 h129 h142 h156)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)

theorem t2750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t2749 ctx m h0 h7 h16 h26 h35 h129 h142 h156)

theorem t2751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t2741 ctx m h0 h7 h15 h26 h129 h142 h156)
    (fun h16 => t2750 ctx m h0 h7 h16 h26 h129 h142 h156)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h129 : W129 m) (h142 : W142 m) (h156 : W156 m) : False :=
  t2751 ctx m h0 h7 h26 h129 h142 h156

theorem t2752 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h79 : W79 m) (h96 : W96 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.five35 (r1712 m) (Seeds.swap_first h126) (Seeds.swap_last h64) (Seeds.swap_last h16) (Seeds.swap_first h79) (Seeds.swap_first h44))
    (fun h65 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))

theorem t2753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h96 : W96 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2752 ctx m h0 h7 h16 h27 h35 h44 h79 h96 h126)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL14 (r554 m) (Seeds.swap_last h44) (Seeds.swap_last h96) (Seeds.swap_first h81) (Seeds.swap_first h69))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL55 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h83) (Seeds.swap_last h69) (Seeds.swap_last h126) h27)

theorem t2754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h69 : W69 m) (h96 : W96 m) : False :=
  branch21 m
    (fun h126 => t2753 ctx m h0 h7 h16 h27 h35 h44 h69 h96 h126)
    (fun h127 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h69 : W69 m) (h96 : W96 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t2754 ctx m h0 h7 h16 h27 h35 h44 h69 h96)

theorem t2756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h69 : W69 m) (h96 : W96 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => t2755 ctx m h0 h7 h16 h27 h44 h69 h96)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L96 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h69 : W69 m) (h96 : W96 m) : False :=
  t2756 ctx m h0 h7 h27 h44 h69 h96

theorem t2757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h124 : W124 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL70 (r1598 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last h27))
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.five36 (r408 m) (Seeds.swap_last h61) (Seeds.swap_last h44) (Seeds.swap_first h69) (Seeds.swap_last h158) h126)
    (fun h70 => Seeds.six5 (r846 m) h70 h126 h44 (Seeds.swap_last h158) (Seeds.swap_last h16) (Seeds.swap_first h0))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2757 ctx m h0 h7 h16 h27 h44 h61 h124 h126 h158)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))

theorem t2759 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit6 (r1838 m) h124 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => t2758 ctx m h0 h7 h16 h27 h44 h124 h126 h158)
    (fun h159 => ctx.cL34 (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h7))
    (fun h160 => ctx.cL20 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 h44)
    (fun h161 => Seeds.five0 (r1982 m) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t2760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t2759 ctx m h0 h7 h16 h27 h44 h124 h126)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L31 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) (h126 : W126 m) : False :=
  t2760 ctx m h0 h7 h27 h44 h124 h126

theorem t2761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem t2762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h129 : W129 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit83 (r4256 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h43))
    (fun h139 => ctx.cL37 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 h98 (Seeds.swap_last h0) (Seeds.swap_first h27) (Seeds.swap_last h139))
    (fun h140 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => ctx.cL163 (r3920 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h129 : W129 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit61 (r2818 m) h157 (Seeds.swap_last h35) (Seeds.swap_first h27) h43 (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => Seeds.five32 m h7 h15 h98 h157 h185)
    (fun h16 => t2762 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h98 h129 h157 h185)
    (fun h17 => ctx.cL195 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h17) h7)

theorem t2764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h129 : W129 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => t2763 ctx m h0 h7 h27 h35 h43 h65 h67 h82 h98 h129 h157 h185)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => L31 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h46 h65 h67)
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h129 : W129 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit111 (r682 m) (Seeds.swap_last h98) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h157)) h0 (Seeds.swap_first h81) (Seeds.swap_last h129))
    (fun h82 => t2764 ctx m h0 h7 h27 h35 h65 h67 h82 h98 h124 h129 h157 h185)
    (fun h83 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem t2766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t2765 ctx m h0 h7 h27 h35 h65 h67 h98 h124 h129 h157 h185)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five37 (r2330 m) h159 (Seeds.swap_first h129) h98 (Seeds.swap_last h185) h7)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h27) (Seeds.swap_first h126) (Seeds.swap_last h7))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL8 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t2766 ctx m h0 h7 h27 h35 h65 h67 h98 h124 h129 h185)
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t2768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL121 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h98)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2767 ctx m h0 h7 h27 h35 h65 h67 h98 h124 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t2761 ctx m h0 h7 h34 h65 h67 h98 h185)
    (fun h35 => t2768 ctx m h0 h7 h27 h35 h65 h67 h98 h185)

theorem t2770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => ctx.cL251 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 h65 (Seeds.swap_last h0) (Seeds.swap_first h27) h80)
    (fun h81 => Seeds.five13 (r120 m) h7 h67 h81 h100 h185)
    (fun h82 => ctx.cK54 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h83 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem t2771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h98 => t2769 ctx m h0 h7 h27 h65 h67 h98 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t2770 ctx m h0 h7 h27 h65 h67 h100 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem L244 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h185 : W185 m) : False :=
  t2771 ctx m h0 h7 h27 h65 h67 h185

theorem t2772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL165 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h120)) h27)
    (fun h80 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t2772 ctx m h0 h7 h17 h27 h65 h69 h120 h140 h159 h185)

theorem t2774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL134 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h27) h185)
    (fun h140 => t2773 ctx m h0 h7 h27 h65 h69 h120 h140 h159 h185)
    (fun h141 => ctx.cL12 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h159 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h141))
    (fun h142 => ctx.cL231 (r872 m) h120 h127 (Seeds.swap_first h0) h142 (Seeds.swap_first h7) h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2775 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => ctx.cL243 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h44 => ctx.cL12 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h44))
    (fun h45 => Seeds.six35 (r3390 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h27) (Seeds.swap_last h120))
    (fun h46 => Seeds.unit6 (r2666 m) h160 (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h47 => ctx.cL16 (r1448 m) (Seeds.swap_first h7) h17 h47 h27)

theorem t2776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => Seeds.unit98 (r1936 m) (Seeds.swap_last h69) h127 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h16)) h27 (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h17 => t2775 ctx m h7 h17 h27 h65 h96 h120 h127 h160 h185)

theorem t2777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t2776 ctx m h0 h7 h27 h65 h69 h96 h120 h127 h160 h185)
    (fun h97 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL266 (r998 m) h127 h120 h157 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h158 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h159 => t2774 ctx m h0 h7 h27 h65 h69 h120 h127 h159 h185)
    (fun h160 => t2777 ctx m h0 h7 h27 h65 h69 h120 h127 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL300 m h0 h7 h14 h27 h120 h157)
    (fun h158 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL134 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h27) h185)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit107 (r1386 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h185)) h16 h27 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2779 ctx m h0 h7 h14 h27 h120 h185)
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => t2780 ctx m h0 h7 h16 h27 h69 h120 h130 h185)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t2782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t2778 ctx m h0 h7 h27 h65 h69 h120 h127 h185)
    (fun h128 => ctx.cL74 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) h65 (Seeds.swap_first h69))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t2781 ctx m h0 h7 h27 h69 h120 h130 h185)
    (fun h131 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t2783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit80 (r1486 m) (Seeds.swap_first h127) (Seeds.swap_first h185) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h65) (Seeds.swap_first h7))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL281 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h124 h80)
    (fun h35 => ctx.cK63 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t2784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL265 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h79) (Seeds.swap_last h27) (Seeds.swap_last h96))
    (fun h80 => t2783 ctx m h0 h7 h17 h27 h65 h69 h80 h96 h124 h127 h138 h185)
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL189 (r126 m) h7 h0 (Seeds.swap_last h14) h69 h96 h124)
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => Seeds.unit80 (r3378 m) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h16) (Seeds.swap_first h124) h96 h185)
    (fun h17 => t2784 ctx m h0 h7 h17 h27 h65 h69 h96 h124 h127 h138 h185)

theorem t2786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL186 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) h185 (Seeds.swap_first h79) (Seeds.swap_first h157) (Seeds.swap_first h127))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five21 (r12 m) h0 h69 h79 (Seeds.swap_last h138) h159)
    (fun h160 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit61 (r670 m) (Seeds.swap_first h82) (Seeds.swap_last h43) h14 (Seeds.swap_last h138) (Seeds.swap_first h157))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.six62 (r1248 m) (Seeds.swap_first h82) h65 (Seeds.swap_last h127) h7 (Seeds.swap_last h45) (Seeds.swap_first h98))
    (fun h46 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h47 => ctx.cL220 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h27) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t2788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t2787 ctx m h0 h7 h14 h27 h65 h82 h98 h124 h127 h138 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h160 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2788 ctx m h0 h7 h14 h27 h65 h82 h98 h124 h127 h138 h185)
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t2790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six24 (r966 m) h27 h98 (Seeds.swap_first h31) h82 h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h32 => Seeds.unit80 (r1486 m) (Seeds.swap_first h127) (Seeds.swap_first h185) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h65) (Seeds.swap_first h7))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t2789 ctx m h0 h7 h27 h35 h65 h69 h82 h98 h124 h127 h138 h185)

theorem t2791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2786 ctx m h0 h27 h65 h69 h79 h98 h124 h127 h138 h185)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t2790 ctx m h0 h7 h27 h65 h69 h82 h98 h124 h127 h138 h185)
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t2785 ctx m h0 h7 h27 h65 h69 h96 h124 h127 h138 h185)
    (fun h97 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h98 => t2791 ctx m h0 h7 h27 h65 h69 h98 h124 h127 h138 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL231 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h100) (Seeds.swap_last h0))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2793 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL186 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) h185 (Seeds.swap_first h79) (Seeds.swap_first h157) (Seeds.swap_first h127))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.six5 (r2186 m) h79 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h124) h159 h65 (Seeds.swap_first h69))
    (fun h160 => ctx.cL134 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h127) (Seeds.swap_first h160) (Seeds.swap_first h185) (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2794 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2793 ctx m h7 h17 h27 h65 h69 h79 h96 h124 h127 h140 h185)
    (fun h80 => ctx.cL14 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) h140 h80)
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL189 (r126 m) h7 h0 (Seeds.swap_last h14) h69 h96 h124)
    (fun h15 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t2794 ctx m h7 h17 h27 h65 h69 h96 h124 h127 h140 h185)

theorem t2796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t2795 ctx m h0 h7 h27 h65 h69 h96 h124 h127 h140 h185)
    (fun h97 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h98 => Seeds.five21 (r2408 m) (Seeds.swap_first h69) h98 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL231 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h100) (Seeds.swap_last h0))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t2792 ctx m h0 h7 h27 h65 h69 h124 h127 h138 h185)
    (fun h139 => ctx.cL232 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) h185 (Seeds.swap_last h27) (Seeds.swap_first h0))
    (fun h140 => t2796 ctx m h0 h7 h27 h65 h69 h124 h127 h140 h185)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL24 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) h69)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => L244 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 h126 (Seeds.swap_last h185))
    (fun h127 => t2797 ctx m h0 h7 h27 h65 h69 h124 h127 h185)
    (fun h128 => ctx.cL74 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) h65 (Seeds.swap_first h69))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h131 => ctx.cL243 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h131 (Seeds.swap_last h185))

theorem t2799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t2782 ctx m h0 h7 h27 h65 h69 h120 h185)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2798 ctx m h0 h7 h27 h65 h69 h124 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h69 : W69 m) (h185 : W185 m) : False :=
  t2799 ctx m h0 h7 h27 h65 h69 h185

theorem t2800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit6 (r1838 m) h124 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL8 (r876 m) h126 (Seeds.swap_first h0) h124 (Seeds.swap_first h161))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L125 ctx, L310 ctx, L96 ctx, L31 ctx, L244 ctx, L107 ctx, t2800 ctx⟩

end SevenDirections.Checked.B34
