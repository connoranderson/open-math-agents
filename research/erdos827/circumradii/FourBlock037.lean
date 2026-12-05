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

/-! Conditional deductions for the seven-point chord proof, block 38. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B37

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL113 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W123 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL183 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W100 m → W156 m → False
  cL251 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W120 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL96 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W69 m → W96 m → False
  cL75 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W46 m → W123 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL91 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W79 m → W123 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL77 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W123 m → False
  ct2926 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → W180 m → False
  ct2957 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → W181 m → False
  ct2958 : ∀ m : Model G, W0 m → W7 m → W79 m → W120 m → W161 m → W184 m → False
  ct2959 : ∀ m : Model G, W0 m → W7 m → W17 m → W28 m → W65 m → W120 m → W129 m → W139 m → W161 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL227 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W141 m → False
  cL185 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W184 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL230 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W80 m → W123 m → False
  cL256 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W123 m → W158 m → False
  cL223 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W100 m → W123 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL226 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W123 m → W138 m → False
  cL201 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W123 m → W161 m → False
  cL205 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W123 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL204 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W123 m → W161 m → False
  cL181 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W138 m → W182 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  ct3032 : ∀ m : Model G, W7 m → W14 m → W46 m → W61 m → W79 m → W98 m → W124 m → W138 m → W160 m → False

theorem t2960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => Seeds.unit98 (r1930 m) (Seeds.swap_last h81) h139 (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h16)) h28 (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h17 => ctx.ct2959 m h0 h7 h17 h28 h65 h120 h129 h139 h161 h184)

theorem t2961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h139 : W139 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.six11 (r3774 m) h120 (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h161) (Seeds.swap_last h139))
    (fun h129 => t2960 ctx m h0 h7 h28 h65 h81 h120 h129 h139 h161 h184)
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t2962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h142 : W142 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => ctx.cL140 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h161) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t2963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t2961 ctx m h0 h7 h28 h65 h81 h120 h139 h161 h184)
    (fun h140 => ctx.cL8 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 h184)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => t2962 ctx m h0 h7 h28 h65 h81 h142 h161 h184)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.ct2958 m h0 h7 h79 h120 h161 h184)
    (fun h80 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => t2963 ctx m h0 h7 h28 h65 h81 h120 h161 h184)
    (fun h82 => Seeds.unit92 (r2826 m) (Seeds.swap_last h65) (Seeds.swap_first h7) h82 (Seeds.swap_last h28) (Seeds.swap_last h0) h184)
    (fun h83 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))

theorem t2965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.ct2926 m h0 h7 h28 h65 h120 h161 h180)
    (fun h181 => ctx.ct2957 m h0 h7 h28 h65 h120 h161 h181)
    (fun h182 => Seeds.five2 (r3074 m) h161 (Seeds.swap_first h28) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2964 ctx m h0 h7 h28 h65 h120 h161 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem L68 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h161 : W161 m) : False :=
  t2965 ctx m h0 h7 h28 h65 h120 h161

theorem t2966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL45 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h15 => ctx.cL20 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h16 => ctx.cL191 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h17 => ctx.cL192 (r126 m) h7 h0 h17 h28 h123 h185)

theorem t2967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.five37 (r1598 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_first h32))
    (fun h33 => t2966 ctx m h0 h7 h28 h33 h65 h66 h123 h185)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t2967 ctx m h0 h7 h28 h65 h66 h100 h123 h185)
    (fun h101 => ctx.cL24 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h101) (Seeds.swap_first h141))

theorem t2969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL183 (r1880 m) (Seeds.swap_last h141) (Seeds.swap_last h182) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL248 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => t2968 ctx m h0 h7 h28 h65 h66 h123 h141 h185)

theorem t2970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2969 ctx m h0 h7 h28 h65 h66 h123 h141)

theorem L227 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h141 : W141 m) : False :=
  t2970 ctx m h0 h7 h28 h66 h123 h141

theorem t2971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL248 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L185 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h123 : W123 m) (h184 : W184 m) : False :=
  t2971 ctx m h0 h7 h28 h66 h123 h184

theorem t2972 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h98 h82)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.six6 (r1832 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h67))

theorem L218 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) : False :=
  t2972 ctx m h0 h7 h28 h67 h82 h98

theorem t2973 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r320 m) (Seeds.swap_last h67) h97 h181)
    (fun h182 => ctx.cL3 (r1736 m) (Seeds.swap_last h123) h182 (Seeds.swap_first h67) h158)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL90 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) h158 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => ctx.cL254 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t2973 ctx m h7 h28 h65 h67 h97 h123 h158)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t2975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2974 ctx m h0 h7 h28 h65 h67 h123 h158)

theorem L206 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h123 : W123 m) (h158 : W158 m) : False :=
  t2975 ctx m h0 h7 h28 h67 h123 h158

theorem t2976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL113 m h0 h7 h15 h28 h70 h123)
    (fun h16 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L230 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h80 : W80 m) (h123 : W123 m) : False :=
  t2976 ctx m h0 h7 h28 h70 h80 h123

theorem t2977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL179 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) h158 (Seeds.swap_last (Seeds.swap_first h7)))

theorem L256 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h70 : W70 m) (h123 : W123 m) (h158 : W158 m) : False :=
  t2977 ctx m h0 h7 h28 h70 h123 h158

theorem t2978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL234 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h100) (Seeds.swap_first h28) (Seeds.swap_last h123))

theorem L223 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h100 : W100 m) (h123 : W123 m) : False :=
  t2978 ctx m h0 h7 h28 h79 h100 h123

theorem t2979 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h79 : W79 m) (h100 : W100 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five21 (r1094 m) h28 h31 h15 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h180))
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2980 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h42 : W42 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.five11 (r3638 m) (Seeds.swap_first h68) (Seeds.swap_first h100) (Seeds.swap_last h42) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit61 (r622 m) (Seeds.swap_first h100) (Seeds.swap_last h79) h68 (Seeds.swap_last h180) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL6 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42) (Seeds.swap_first h17))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.five13 (r504 m) h68 (Seeds.swap_last h42) (Seeds.swap_first h100) h28 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => t2980 ctx m h0 h17 h42 h68 h79 h100 h128 h161 h180)

theorem t2982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => t2981 ctx m h0 h17 h28 h42 h68 h79 h100 h128 h180)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h79 : W79 m) (h100 : W100 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t2979 ctx m h0 h15 h28 h79 h100 h128 h180)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => t2982 ctx m h0 h7 h17 h28 h68 h79 h100 h128 h180)

theorem t2984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h79 : W79 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => ctx.cL3 (r440 m) (Seeds.swap_last h79) h96 (Seeds.swap_first h28) h180)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h100 => t2983 ctx m h0 h7 h28 h68 h79 h100 h128 h180)
    (fun h101 => Seeds.unit60 (r2065 m) h128 h28 (Seeds.swap_first h101))

theorem t2985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t2984 ctx m h0 h7 h28 h68 h79 h128 h180)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem L56 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h79 : W79 m) (h128 : W128 m) (h180 : W180 m) : False :=
  t2985 ctx m h0 h7 h28 h79 h128 h180

theorem t2986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.five13 (r1134 m) (Seeds.swap_last h28) h138 (Seeds.swap_first h43) (Seeds.swap_last h17) (Seeds.swap_last h80))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL77 m h0 h7 h28 h46 h80 h123)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL151 m h0 h7 h16 h28 h80 h123)
    (fun h17 => t2986 ctx m h0 h7 h17 h28 h80 h123 h138)

theorem L226 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) (h138 : W138 m) : False :=
  t2987 ctx m h0 h7 h28 h80 h123 h138

theorem t2988 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h80 : W80 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => ctx.cL87 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h28) (Seeds.swap_last h80) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL75 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2988 ctx m h7 h28 h65 h80 h123 h161)

theorem L201 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) (h161 : W161 m) : False :=
  t2989 ctx m h0 h7 h28 h80 h123 h161

theorem t2990 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h82 : W82 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => ctx.cL74 (r1862 m) h181 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL71 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2990 ctx m h7 h28 h65 h82 h123 h161)

theorem L205 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h123 : W123 m) (h161 : W161 m) : False :=
  t2991 ctx m h0 h7 h28 h82 h123 h161

theorem t2992 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r992 m) h127 h138 (Seeds.swap_first h180))
    (fun h139 => ctx.cL20 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => L218 ctx (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h141) (Seeds.swap_last h46) (Seeds.swap_last h83))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t2993 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => Seeds.six76 (r252 m) h125 (Seeds.swap_first h83) h61 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h42) h7 (Seeds.swap_last (Seeds.swap_first h180)) h31 h14)
    (fun h43 => Seeds.unit60 (r2109 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t2992 ctx m h7 h14 h28 h46 h61 h83 h125 h127 h180)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => ctx.cL158 (r422 m) h97 (Seeds.swap_last h61) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h98 => ctx.cL312 (r126 m) h7 h0 h61 h35 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h99 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r992 m) h127 h138 (Seeds.swap_first h180))
    (fun h139 => ctx.cL20 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => t2994 ctx m h0 h7 h14 h28 h35 h61 h83 h125 h141 h180)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t2996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t2995 ctx m h0 h7 h14 h28 h35 h61 h83 h125 h127 h158 h180)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.six74 (r3918 m) (Seeds.swap_first h0) (Seeds.swap_first h28) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t2997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2993 ctx m h7 h14 h28 h31 h61 h83 h125 h127 h180)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => t2996 ctx m h0 h7 h14 h28 h35 h61 h83 h125 h127 h180)

theorem t2998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit80 (r1580 m) h61 (Seeds.swap_last h83) h28 h180 (Seeds.swap_last h14) (Seeds.swap_first h126))
    (fun h127 => t2997 ctx m h0 h7 h14 h28 h61 h83 h125 h127 h180)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t2999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h61 : W61 m) (h68 : W68 m) (h83 : W83 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit111 (r2796 m) (Seeds.swap_first h31) (Seeds.swap_last h68) h15 (Seeds.swap_first h180) (Seeds.swap_last h28) h83)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL143 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) h35 h83 (Seeds.swap_first h15))

theorem t3000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => t2999 ctx m h0 h15 h28 h61 h68 h83 h128 h180)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t3001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six49 (r3326 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h32 => ctx.cL179 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h125) (Seeds.swap_first h32))
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL143 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) h35 h83 (Seeds.swap_first h15))

theorem t3002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => t3000 ctx m h0 h15 h28 h61 h83 h125 h128 h180)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => t3001 ctx m h0 h15 h28 h61 h83 h125 h130 h180)
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t3003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h156 : W156 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.six31 (r2424 m) (Seeds.swap_first h7) (Seeds.swap_first h126) (Seeds.swap_first h180) (Seeds.swap_last h28) (Seeds.swap_last h17) (Seeds.swap_last h83) (Seeds.swap_first h61))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => ctx.cL12 (r126 m) h7 h0 h66 h128)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit60 (r673 m) h83 (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t3004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => t3003 ctx m h0 h7 h17 h28 h61 h66 h83 h125 h156 h180)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => L68 ctx (r272 m) h61 h66 h100 h83 (Seeds.swap_first h180) (Seeds.swap_first h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit59 (r1543 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h7) (Seeds.swap_last h125) h17 h61)

theorem t3005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h61 : W61 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h125 : W125 m) (h156 : W156 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => ctx.cL142 (r3656 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h100) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h7))
    (fun h139 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => ctx.cL114 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h61) h156)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t3006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h61 : W61 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => t3005 ctx m h0 h7 h17 h61 h68 h83 h100 h125 h156 h180)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit59 (r1543 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h7) (Seeds.swap_last h125) h17 h61)

theorem t3007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h100 : W100 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => t3004 ctx m h0 h7 h17 h28 h61 h66 h83 h100 h125 h180)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => t3006 ctx m h0 h7 h17 h28 h61 h68 h83 h100 h125 h180)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t3008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => ctx.cL278 (r126 m) h7 h0 h17 h61 h97 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h98 => ctx.cL117 (r2576 m) (Seeds.swap_last h125) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h98) (Seeds.swap_last h17))
    (fun h99 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h100 => t3007 ctx m h0 h7 h17 h28 h61 h83 h100 h125 h180)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h83 : W83 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2998 ctx m h0 h7 h14 h28 h61 h83 h125 h180)
    (fun h15 => t3002 ctx m h0 h7 h15 h28 h61 h83 h125 h180)
    (fun h16 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h17 => t3008 ctx m h0 h7 h17 h28 h61 h83 h125 h180)

theorem t3010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3009 ctx m h0 h7 h28 h61 h83 h125 h180)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L52 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h125 : W125 m) (h180 : W180 m) : False :=
  t3010 ctx m h0 h7 h28 h83 h125 h180

theorem t3011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h100 : W100 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL75 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L204 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h100 : W100 m) (h123 : W123 m) (h161 : W161 m) : False :=
  t3011 ctx m h0 h7 h28 h100 h123 h161

theorem t3012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => L227 ctx (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL89 m h0 h7 h28 h71 h123)

theorem t3013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t3012 ctx m h0 h7 h28 h65 h97 h123 h127 h138 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL91 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h100) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t3014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h123 : W123 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL78 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) h182 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h34 => ctx.cL24 m h0 h7 h28 h34 h138)
    (fun h35 => t3013 ctx m h0 h7 h28 h35 h65 h123 h127 h138 h182)

theorem t3015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h123 : W123 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t3014 ctx m h0 h7 h14 h28 h65 h123 h127 h138 h182)
    (fun h128 => ctx.cL115 m h0 h7 h28 h123 h128)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h123 : W123 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3015 ctx m h0 h7 h14 h28 h65 h123 h138 h182)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL192 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) h182 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))
    (fun h17 => ctx.cL183 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) h123 (Seeds.swap_last (Seeds.swap_first h65)) h28)

theorem t3017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t3016 ctx m h0 h7 h28 h65 h123 h138 h182)

theorem L181 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h138 : W138 m) (h182 : W182 m) : False :=
  t3017 ctx m h0 h7 h28 h123 h138 h182

theorem t3018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h69 : W69 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five36 (r408 m) (Seeds.swap_last h61) (Seeds.swap_last h44) (Seeds.swap_first h69) (Seeds.swap_last h158) h126)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))

theorem t3019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL96 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) (Seeds.swap_first h16) (Seeds.swap_last h67) (Seeds.swap_first h28) h0)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t3018 ctx m h0 h7 h28 h44 h69 h126 h142 h158)
    (fun h70 => Seeds.six5 (r846 m) h70 h126 h44 (Seeds.swap_last h158) (Seeds.swap_last h16) (Seeds.swap_first h0))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit59 (r2504 m) h44 (Seeds.swap_first h180) h158 (Seeds.swap_first h61) (Seeds.swap_first h126))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))

theorem t3021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h63 : W63 m) (h81 : W81 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL22 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h142) h67 h0)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.six5 (r846 m) h70 h126 h44 (Seeds.swap_last h158) (Seeds.swap_last h16) (Seeds.swap_first h0))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h81 : W81 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five7 (r150 m) h61 h0 h184 (Seeds.swap_first h126) (Seeds.swap_last h142))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t3021 ctx m h0 h7 h16 h44 h63 h81 h126 h142 h158)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))

theorem t3023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h81 : W81 m) (h125 : W125 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => t3020 ctx m h0 h7 h28 h44 h126 h142 h158 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t3022 ctx m h0 h7 h16 h28 h44 h81 h126 h142 h158 h184)
    (fun h185 => ctx.cL237 m h0 h7 h28 h44 h158 h185)

theorem t3024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h81 : W81 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL14 (r1130 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_first h123) (Seeds.swap_first h142))
    (fun h124 => ctx.cL251 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h142 h124 (Seeds.swap_first h0) (Seeds.swap_first h7) h158)
    (fun h125 => t3023 ctx m h0 h7 h16 h28 h44 h81 h125 h126 h142 h158)

theorem t3025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3019 ctx m h0 h7 h16 h28 h44 h79 h126 h142 h158)
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => t3024 ctx m h0 h7 h16 h28 h44 h81 h126 h142 h158)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t3026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t3025 ctx m h0 h7 h16 h28 h44 h126 h142 h158)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t3027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t3026 ctx m h0 h7 h16 h28 h126 h142 h158)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L94 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) : False :=
  t3027 ctx m h0 h7 h28 h126 h142 h158

theorem t3028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) (h125 : W125 m) (h126 : W126 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit100 (r3473 m) h180 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h125 : W125 m) (h126 : W126 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit80 (r2182 m) h126 (Seeds.swap_last (Seeds.swap_first h161)) h14 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h28) (Seeds.swap_first h61))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t3028 ctx m h0 h16 h28 h61 h125 h126 h180)
    (fun h17 => Seeds.unit59 (r1543 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h7) (Seeds.swap_last h125) h17 h61)

theorem t3030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h126 : W126 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => ctx.cL8 (r876 m) h126 (Seeds.swap_first h0) h124 (Seeds.swap_first h161))
    (fun h125 => t3029 ctx m h0 h7 h28 h61 h125 h126 h161 h180)

theorem t3031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h126 : W126 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3030 ctx m h0 h7 h28 h61 h126 h161 h180)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit66 (r205 m) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h180) (Seeds.swap_first h65))

theorem L306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h126 : W126 m) (h161 : W161 m) (h180 : W180 m) : False :=
  t3031 ctx m h0 h7 h28 h126 h161 h180

theorem t3032 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h138))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL66 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h183) (Seeds.swap_first h124))
    (fun h184 => ctx.cL20 (r398 m) h79 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.six74 (r84 m) (Seeds.swap_first h124) (Seeds.swap_first h185) (Seeds.swap_last h98) h14 h7 (Seeds.swap_first h160) (Seeds.swap_last h61))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L68 ctx, L227 ctx, L185 ctx, L218 ctx, L206 ctx, L230 ctx, L256 ctx, L223 ctx, L56 ctx, L226 ctx, L201 ctx, L205 ctx, L52 ctx, L204 ctx, L181 ctx, L94 ctx, L306 ctx, t3032 ctx⟩

end SevenDirections.Checked.B37
