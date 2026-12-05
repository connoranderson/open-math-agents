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
import FourLabels40
import FourLabels41
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 58. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B57

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL133 : ∀ m : Model G, W0 m → W7 m → W27 m → W64 m → W159 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL48 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W183 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL120 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W158 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL130 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W97 m → W141 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL113 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W123 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL102 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W83 m → W126 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL127 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W182 m → False
  cL19 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W121 m → W138 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL55 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → W130 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL125 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W142 m → W157 m → False
  cL96 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W69 m → W96 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL75 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W46 m → W123 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL91 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W79 m → W123 m → False
  cL77 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W123 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL94 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W142 m → W158 m → False
  cL162 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W80 m → W138 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL137 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W158 m → W181 m → False
  cL101 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W81 m → W127 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL146 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W122 m → W126 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL112 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W129 m → W139 m → False
  cL116 : ∀ m : Model G, W0 m → W7 m → W44 m → W97 m → W125 m → W128 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL148 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W100 m → W159 m → False
  cL132 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W138 m → W157 m → False
  cL131 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W47 m → W100 m → W158 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL170 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W71 m → W126 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL81 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W45 m → W67 m → W130 m → False
  cL83 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W130 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL53 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W130 m → W140 m → False
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  cL85 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W67 m → W130 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL76 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W69 m → W121 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  cL72 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W98 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL159 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W97 m → W156 m → False
  cL118 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W98 m → False
  cL40 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W46 m → W131 m → False
  cL110 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W129 m → W139 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL168 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W70 m → W126 m → False
  cL144 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W42 m → W83 m → W131 m → False
  cL104 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W65 m → False
  cL122 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → W126 m → False
  cL124 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → W158 m → False
  cL129 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → W130 m → False
  cL171 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W126 m → W161 m → False
  cL156 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W65 m → W66 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL135 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W125 m → W126 m → False
  cL63 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W100 m → W180 m → False
  cL105 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W124 m → W126 m → False
  cL67 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W120 m → W130 m → W159 m → False
  cL97 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W79 m → W129 m → W138 m → False
  cL54 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W81 m → W130 m → W140 m → False
  cL167 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W120 m → W143 m → False
  cL169 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → W130 m → W140 m → False
  cL79 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W66 m → W127 m → W180 m → False
  cL95 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W127 m → W138 m → W182 m → False
  cL175 : ∀ m : Model G, W0 m → W8 m → W17 m → W44 m → W67 m → W139 m → W182 m → False
  cL149 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W33 m → W47 m → W64 m → W130 m → False
  cL106 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W130 m → W141 m → False
  cL58 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W66 m → W96 m → W129 m → False
  cL109 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W47 m → W66 m → W100 m → False
  cL174 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W66 m → W139 m → False
  cL100 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W101 m → W143 m → W157 m → W180 m → False
  cL108 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W65 m → W80 m → W141 m → False
  ct4496 : ∀ m : Model G, W0 m → W7 m → W21 m → W28 m → W39 m → W42 m → W49 m → W65 m → W75 m → W123 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct4499 : ∀ m : Model G, W0 m → W7 m → W28 m → W42 m → W49 m → W65 m → W123 m → False
  ct4528 : ∀ m : Model G, W0 m → W7 m → W28 m → W42 m → W52 m → W65 m → W123 m → False
  ct4564 : ∀ m : Model G, W0 m → W7 m → W21 m → W28 m → W42 m → W53 m → W65 m → W123 m → False
  ct4580 : ∀ m : Model G, W0 m → W7 m → W22 m → W28 m → W42 m → W53 m → W65 m → W72 m → W88 m → W103 m → W123 m → W137 m → False

theorem t4497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch12 m
    (fun h72 => ctx.cL20 (r1543 m) (Seeds.swap_last (Seeds.swap_first h72)) (Seeds.swap_first h21) (Seeds.swap_first h39))
    (fun h73 => ctx.cL20 (r2263 m) (Seeds.swap_last (Seeds.swap_first h73)) (Seeds.swap_first h39) (Seeds.swap_first h21))
    (fun h74 => ctx.cL21 (r724 m) (Seeds.swap_first h0) h21 h7 h39 h49 h74)
    (fun h75 => ctx.ct4496 m h0 h7 h21 h28 h39 h42 h49 h65 h75 h123)
    (fun h76 => ctx.cL20 (r2047 m) h76 (Seeds.swap_last (Seeds.swap_first h21)) (Seeds.swap_last (Seeds.swap_first h39)))
    (fun h77 => ctx.cL20 (r2767 m) h77 (Seeds.swap_last (Seeds.swap_first h39)) (Seeds.swap_last (Seeds.swap_first h21)))

theorem t4498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL19 (r2900 m) (Seeds.swap_first h49) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)) h38 (Seeds.swap_last h0))
    (fun h39 => t4497 ctx m h0 h7 h21 h28 h39 h42 h49 h65 h123)
    (fun h40 => ctx.cL40 (r724 m) (Seeds.swap_first h0) h21 h7 h40 h28 h49 h65)
    (fun h41 => ctx.cL41 (r1 m) h0 h7 h21 h28 h41 h123)

theorem t4499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h49 : W49 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL17 (r1 m) h0 h7 h20 h28 h49 h123)
    (fun h21 => t4498 ctx m h0 h7 h21 h28 h42 h49 h65 h123)
    (fun h22 => ctx.cL42 (r1 m) h0 h7 h22 h28 h49 h123)
    (fun h23 => ctx.cL43 (r127 m) h7 h0 h23 h28 h49 h123)

theorem t4500 (ctx : Inputs G) (m : Model G) (h41 : W41 m) (h65 : W65 m) (h72 : W72 m) (h85 : W85 m) (h104 : W104 m) (h115 : W115 m) (h191 : W191 m) : False :=
  branch18 m
    (fun h108 => ctx.cL49 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h104) h115 (Seeds.swap_first h65) (Seeds.swap_last h108) h191)
    (fun h109 => ctx.cL1 (r593 m) (Seeds.swap_last h109) (Seeds.swap_last h115))
    (fun h110 => ctx.cL1 (r665 m) h104 h110)
    (fun h111 => ctx.cL50 (r687 m) (Seeds.swap_last h104) (Seeds.swap_last h85) (Seeds.swap_last h115) (Seeds.swap_last h72) h111 (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h191)))
    (fun h112 => ctx.cL1 (r2765 m) h41 h112)
    (fun h113 => ctx.cL51 (r687 m) (Seeds.swap_last h104) (Seeds.swap_last h85) (Seeds.swap_last h115) (Seeds.swap_last h72) (Seeds.swap_first h113) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h191)))

theorem t4501 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h104 : W104 m) (h118 : W118 m) (h123 : W123 m) (h165 : W165 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL53 (r783 m) (Seeds.swap_first h42) h28 h52 h32 (Seeds.swap_last h41) h118 (Seeds.swap_last h104))
    (fun h33 => ctx.cL54 (r783 m) (Seeds.swap_first h42) h28 h33 (Seeds.swap_last h41) (Seeds.swap_first h165) h118 (Seeds.swap_last h104))
    (fun h34 => ctx.cL55 (r783 m) (Seeds.swap_first h42) h28 h34 (Seeds.swap_last h41) (Seeds.swap_first h165) h118)
    (fun h35 => ctx.cL56 (r4683 m) (Seeds.swap_first h41) (Seeds.swap_first h104) (Seeds.swap_last h165) (Seeds.swap_first h118) h35 h42)

theorem t4502 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h72 : W72 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) (h165 : W165 m) (h191 : W191 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r467 m) (Seeds.swap_last h85) (Seeds.swap_last h114))
    (fun h115 => t4500 ctx m h41 h65 h72 h85 h104 h115 h191)
    (fun h116 => ctx.cL1 (r689 m) (Seeds.swap_last h104) h116)
    (fun h117 => ctx.cL52 (r4683 m) (Seeds.swap_first h41) (Seeds.swap_first h104) (Seeds.swap_last h165) (Seeds.swap_last h117) (Seeds.swap_last h28) h42)
    (fun h118 => t4501 ctx m h7 h28 h41 h42 h52 h104 h118 h123 h165)
    (fun h119 => ctx.cL20 (r785 m) (Seeds.swap_first h42) h52 h119)

theorem t4503 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h20 : W20 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h76 : W76 m) (h85 : W85 m) (h115 : W115 m) (h144 : W144 m) (h191 : W191 m) : False :=
  branch15 m
    (fun h90 => ctx.cL58 (r629 m) (Seeds.swap_last h20) (Seeds.swap_last h90) (Seeds.swap_last h85) (Seeds.swap_first h52) (Seeds.swap_last h115) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h144)))
    (fun h91 => ctx.cL1 (r587 m) (Seeds.swap_last h91) (Seeds.swap_last h115))
    (fun h92 => ctx.cL1 (r629 m) (Seeds.swap_last h20) h92)
    (fun h93 => ctx.cL59 (r2051 m) h76 (Seeds.swap_last h93) h85 (Seeds.swap_first h191) (Seeds.swap_last h65) (Seeds.swap_last h115))
    (fun h94 => ctx.cL1 (r2051 m) h76 h94)
    (fun h95 => ctx.cL60 (r3716 m) (Seeds.swap_last (Seeds.swap_first h115)) h95 (Seeds.swap_last h42) (Seeds.swap_last h20) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h144)))

theorem t4504 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h76 : W76 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) (h144 : W144 m) (h165 : W165 m) (h191 : W191 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r467 m) (Seeds.swap_last h85) (Seeds.swap_last h114))
    (fun h115 => t4503 ctx m h7 h20 h42 h52 h65 h76 h85 h115 h144 h191)
    (fun h116 => ctx.cL1 (r689 m) (Seeds.swap_last h104) h116)
    (fun h117 => ctx.cL52 (r4683 m) (Seeds.swap_first h41) (Seeds.swap_first h104) (Seeds.swap_last h165) (Seeds.swap_last h117) (Seeds.swap_last h28) h42)
    (fun h118 => t4501 ctx m h7 h28 h41 h42 h52 h104 h118 h123 h165)
    (fun h119 => ctx.cL20 (r785 m) (Seeds.swap_first h42) h52 h119)

theorem t4505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) (h144 : W144 m) (h165 : W165 m) (h191 : W191 m) : False :=
  branch12 m
    (fun h72 => t4502 ctx m h7 h28 h41 h42 h52 h65 h72 h85 h104 h123 h165 h191)
    (fun h73 => ctx.cL0 (r2205 m) (Seeds.swap_first h73) h65 h85)
    (fun h74 => ctx.cL1 (r657 m) (Seeds.swap_last h74) h104)
    (fun h75 => ctx.cL57 (r1 m) h0 h7 h20 h28 h52 h75 h104)
    (fun h76 => t4504 ctx m h7 h20 h28 h41 h42 h52 h65 h76 h85 h104 h123 h144 h165 h191)
    (fun h77 => ctx.cL20 (r2925 m) (Seeds.swap_first h85) (Seeds.swap_first h65) (Seeds.swap_first h77))

theorem t4506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) (h133 : W133 m) (h144 : W144 m) (h165 : W165 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => ctx.cL47 (r4322 m) (Seeds.swap_first h20) (Seeds.swap_first h52) (Seeds.swap_first h41) (Seeds.swap_last h187) h7)
    (fun h188 => ctx.cL18 (r4406 m) (Seeds.swap_last (Seeds.swap_first h104)) (Seeds.swap_last (Seeds.swap_first h188)) (Seeds.swap_last h7))
    (fun h189 => ctx.cL20 (r951 m) (Seeds.swap_last h144) h133 (Seeds.swap_first h189))
    (fun h190 => ctx.cL48 (r4 m) h0 h20 h28 h65 h190)
    (fun h191 => t4505 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h85 h104 h123 h144 h165 h191)

theorem t4507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) (h133 : W133 m) (h144 : W144 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1065 m) (Seeds.swap_last h133) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL1 (r1395 m) (Seeds.swap_last h52) (Seeds.swap_last h164))
    (fun h165 => t4506 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h85 h104 h123 h133 h144 h165)
    (fun h166 => ctx.cL20 (r1629 m) (Seeds.swap_first h144) h123 (Seeds.swap_first h166))
    (fun h167 => ctx.cL61 (r4380 m) (Seeds.swap_first h104) (Seeds.swap_first h41) (Seeds.swap_first h52) (Seeds.swap_last (Seeds.swap_first h167)) h65 (Seeds.swap_last h0))

theorem t4508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) (h133 : W133 m) : False :=
  branch24 m
    (fun h144 => t4507 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h85 h104 h123 h133 h144)
    (fun h145 => ctx.cL20 (r627 m) (Seeds.swap_last h20) (Seeds.swap_last h85) (Seeds.swap_last h145))
    (fun h146 => ctx.cL1 (r1393 m) (Seeds.swap_last h52) (Seeds.swap_last h146))
    (fun h147 => ctx.cL62 (r4380 m) (Seeds.swap_first h104) (Seeds.swap_first h41) (Seeds.swap_first h20) (Seeds.swap_last (Seeds.swap_first h147)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h148 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h149 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))

theorem t4509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h85 : W85 m) (h104 : W104 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => ctx.cL46 (r1 m) h0 h7 h20 h28 h41 h104 h132)
    (fun h133 => t4508 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h85 h104 h123 h133)
    (fun h134 => ctx.cL0 (r5 m) h0 h20 h134)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL63 (r402 m) h85 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h28) h0 (Seeds.swap_first h41) h136)
    (fun h137 => ctx.cL20 (r5 m) h0 h20 h137)

theorem t4510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h85 : W85 m) (h123 : W123 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL1 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h103))
    (fun h104 => t4509 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h85 h104 h123)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL1 (r2763 m) h41 h106)
    (fun h107 => ctx.cL20 (r4683 m) (Seeds.swap_first h41) (Seeds.swap_last (Seeds.swap_first h107)) (Seeds.swap_last h28))

theorem t4511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h73 : W73 m) (h87 : W87 m) (h117 : W117 m) (h132 : W132 m) (h145 : W145 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r75 m) (Seeds.swap_last h12) (Seeds.swap_last h42))
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL66 (r4323 m) (Seeds.swap_first h20) (Seeds.swap_first h52) (Seeds.swap_last h87) h14 h42)
    (fun h15 => ctx.cL67 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h145 h42 h52 h117)
    (fun h16 => ctx.cL68 (r2263 m) (Seeds.swap_last (Seeds.swap_first h73)) h41 (Seeds.swap_last h0) (Seeds.swap_first h132) (Seeds.swap_last h20) h16)
    (fun h17 => ctx.cL69 (r4323 m) (Seeds.swap_first h20) (Seeds.swap_first h52) (Seeds.swap_last h117) h7 h17 h42)

theorem t4512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h73 : W73 m) (h87 : W87 m) (h103 : W103 m) (h132 : W132 m) (h145 : W145 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r473 m) (Seeds.swap_last h103) (Seeds.swap_last h114))
    (fun h115 => ctx.cL65 (r4453 m) (Seeds.swap_first h52) (Seeds.swap_first h20) (Seeds.swap_last h145) (Seeds.swap_last (Seeds.swap_first h87)) (Seeds.swap_last h115) (Seeds.swap_first h42))
    (fun h116 => ctx.cL0 (r785 m) (Seeds.swap_first h42) h52 h116)
    (fun h117 => t4511 ctx m h0 h7 h20 h41 h42 h52 h73 h87 h117 h132 h145)
    (fun h118 => ctx.cL70 (r61 m) h42 h7 h20 h118 h145)
    (fun h119 => ctx.cL20 (r785 m) (Seeds.swap_first h42) h52 h119)

theorem t4513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h73 : W73 m) (h87 : W87 m) (h103 : W103 m) (h132 : W132 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r945 m) (Seeds.swap_last h132) (Seeds.swap_last h144))
    (fun h145 => t4512 ctx m h0 h7 h20 h41 h42 h52 h73 h87 h103 h132 h145)
    (fun h146 => ctx.cL1 (r1393 m) (Seeds.swap_last h52) (Seeds.swap_last h146))
    (fun h147 => ctx.cL1 (r1897 m) (Seeds.swap_last h87) (Seeds.swap_last h147))
    (fun h148 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h149 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))

theorem t4514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h73 : W73 m) (h87 : W87 m) (h103 : W103 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => t4513 ctx m h0 h7 h20 h41 h42 h52 h73 h87 h103 h132)
    (fun h133 => ctx.cL0 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_first h133))
    (fun h134 => ctx.cL0 (r5 m) h0 h20 h134)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL71 (r1 m) h0 h7 h20 h28 h123 h136)
    (fun h137 => ctx.cL20 (r5 m) h0 h20 h137)

theorem t4515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h123 : W123 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r345 m) (Seeds.swap_last h73) (Seeds.swap_last h102))
    (fun h103 => t4514 ctx m h0 h7 h20 h28 h41 h42 h52 h73 h87 h103 h123)
    (fun h104 => ctx.cL72 (r127 m) h7 h0 (Seeds.swap_last h20) (Seeds.swap_first h65) h73 h52 (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL1 (r2763 m) h41 h106)
    (fun h107 => ctx.cL20 (r4683 m) (Seeds.swap_first h41) (Seeds.swap_last (Seeds.swap_first h107)) (Seeds.swap_last h28))

theorem t4516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h87 : W87 m) (h123 : W123 m) : False :=
  branch12 m
    (fun h72 => ctx.cL64 (r162 m) h72 h0 h65 h87 h41 (Seeds.swap_first h52))
    (fun h73 => t4515 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h73 h87 h123)
    (fun h74 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h75 => ctx.cL0 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) h87)
    (fun h76 => ctx.cL73 (r1492 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 h0 h76 h52 (Seeds.swap_first h41))
    (fun h77 => ctx.cL20 (r3141 m) (Seeds.swap_first h87) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h77)))

theorem t4517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h41 : W41 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t4510 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h85 h123)
    (fun h86 => ctx.cL1 (r627 m) (Seeds.swap_last h20) h86)
    (fun h87 => t4516 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h87 h123)
    (fun h88 => ctx.cL20 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h88 h52)
    (fun h89 => ctx.cL18 (r3250 m) (Seeds.swap_first h65) h89 h41)

theorem t4518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h28 : W28 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL45 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h20 h7 (Seeds.swap_first h123))
    (fun h40 => ctx.cL1 (r1329 m) h40 h52)
    (fun h41 => t4517 ctx m h0 h7 h20 h28 h41 h42 h52 h65 h123)

theorem t4519 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h87 : W87 m) (h104 : W104 m) (h145 : W145 m) (h158 : W158 m) (h167 : W167 m) : False :=
  branch29 m
    (fun h174 => ctx.cL1 (r1187 m) (Seeds.swap_last h145) (Seeds.swap_last h174))
    (fun h175 => ctx.cL1 (r1289 m) (Seeds.swap_last h158) h175)
    (fun h176 => ctx.cL1 (r1397 m) (Seeds.swap_last h52) h176)
    (fun h177 => ctx.cL81 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h52) (Seeds.swap_last h158) h177 h39 (Seeds.swap_last h104))
    (fun h178 => ctx.cL1 (r3521 m) h167 h178)
    (fun h179 => ctx.cL82 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 h23 (Seeds.swap_first h145) h42 (Seeds.swap_last (Seeds.swap_first h179)))

theorem t4520 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h87 : W87 m) (h104 : W104 m) (h123 : W123 m) (h145 : W145 m) (h167 : W167 m) : False :=
  branch26 m
    (fun h156 => ctx.cL35 (r60 m) h42 h7 h156 h123)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => t4519 ctx m h7 h23 h28 h39 h42 h52 h87 h104 h145 h158 h167)
    (fun h159 => ctx.cL83 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h52) (Seeds.swap_first h159) h167 h39 (Seeds.swap_last h104))
    (fun h160 => ctx.cL84 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h52) h160 h167 h39 (Seeds.swap_last h104))
    (fun h161 => ctx.cL85 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h52) h161 h167 h39 (Seeds.swap_last h104))

theorem t4521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h104 : W104 m) (h123 : W123 m) (h145 : W145 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1059 m) (Seeds.swap_last h39) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1185 m) (Seeds.swap_last h145) (Seeds.swap_last h163))
    (fun h164 => ctx.cL1 (r1395 m) (Seeds.swap_last h52) (Seeds.swap_last h164))
    (fun h165 => ctx.cL79 (r3052 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h165) (Seeds.swap_last h52) (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h73)))
    (fun h166 => ctx.cL80 (r3247 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h104) (Seeds.swap_last h166) (Seeds.swap_last h7) h23)
    (fun h167 => t4520 ctx m h7 h23 h28 h39 h42 h52 h87 h104 h123 h145 h167)

theorem t4522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h104 : W104 m) (h123 : W123 m) (h132 : W132 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r945 m) (Seeds.swap_last h132) (Seeds.swap_last h144))
    (fun h145 => t4521 ctx m h0 h7 h23 h28 h39 h42 h52 h65 h73 h87 h104 h123 h145)
    (fun h146 => ctx.cL1 (r1393 m) (Seeds.swap_last h52) (Seeds.swap_last h146))
    (fun h147 => ctx.cL1 (r1897 m) (Seeds.swap_last h87) (Seeds.swap_last h147))
    (fun h148 => ctx.cL1 (r2067 m) (Seeds.swap_last h23) h148)
    (fun h149 => ctx.cL86 (r4512 m) (Seeds.swap_last (Seeds.swap_first h52)) (Seeds.swap_first h149) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last h73) h28 (Seeds.swap_first h0))

theorem t4523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h104 : W104 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => t4522 ctx m h0 h7 h23 h28 h39 h42 h52 h65 h73 h87 h104 h123 h132)
    (fun h133 => ctx.cL1 (r1057 m) (Seeds.swap_last h39) (Seeds.swap_last h133))
    (fun h134 => ctx.cL20 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h134)))
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL1 (r2065 m) (Seeds.swap_last h23) h136)
    (fun h137 => ctx.cL87 (r978 m) h39 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h137 h52 h7)

theorem t4524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h123 : W123 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r345 m) (Seeds.swap_last h73) (Seeds.swap_last h102))
    (fun h103 => ctx.cL78 (r127 m) h7 h0 h23 h28 h103 h123)
    (fun h104 => t4523 ctx m h0 h7 h23 h28 h39 h42 h52 h65 h73 h87 h104 h123)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r1091 m) h28 (Seeds.swap_last h52) (Seeds.swap_last h106))
    (fun h107 => ctx.cL20 (r981 m) h39 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h107)))

theorem t4525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h73 : W73 m) (h123 : W123 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL0 (r2205 m) (Seeds.swap_first h73) h65 h85)
    (fun h86 => ctx.cL77 (r1 m) h0 h7 h28 h52 h86 h123)
    (fun h87 => t4524 ctx m h0 h7 h23 h28 h39 h42 h52 h65 h73 h87 h123)
    (fun h88 => ctx.cL1 (r2043 m) h23 h88)
    (fun h89 => ctx.cL20 (r2205 m) (Seeds.swap_first h73) h65 (Seeds.swap_first h89))

theorem t4526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch12 m
    (fun h72 => ctx.cL76 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 (Seeds.swap_last h23) h7 (Seeds.swap_first h123) h72)
    (fun h73 => t4525 ctx m h0 h7 h23 h28 h39 h42 h52 h65 h73 h123)
    (fun h74 => ctx.cL88 (r1 m) h0 h7 h28 h74 h123)
    (fun h75 => ctx.cL20 (r2041 m) h23 (Seeds.swap_last h75) (Seeds.swap_last h39))
    (fun h76 => ctx.cL1 (r2041 m) h23 h76)
    (fun h77 => ctx.cL89 (r1 m) h0 h7 h28 h77 h123)

theorem t4527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h23 : W23 m) (h28 : W28 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => ctx.cL75 (r1 m) h0 h7 h28 h38 h52 h123)
    (fun h39 => t4526 ctx m h0 h7 h23 h28 h39 h42 h52 h65 h123)
    (fun h40 => ctx.cL1 (r1329 m) h40 h52)
    (fun h41 => ctx.cL18 (r4584 m) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h41)) h123)

theorem t4528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h52 : W52 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t4518 ctx m h0 h7 h20 h28 h42 h52 h65 h123)
    (fun h21 => ctx.cL74 (r1580 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h123 h52 h28)
    (fun h22 => ctx.cL1 (r1323 m) h22 h52)
    (fun h23 => t4527 ctx m h0 h7 h23 h28 h42 h52 h65 h123)

theorem t4529 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h21 : W21 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h86 : W86 m) (h115 : W115 m) (h145 : W145 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL1 (r581 m) (Seeds.swap_last h55) (Seeds.swap_last h115))
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL94 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h86 h42 h57 h115)
    (fun h58 => ctx.cL95 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h145 (Seeds.swap_last (Seeds.swap_first h53)) h58 (Seeds.swap_first h42) (Seeds.swap_last h115))
    (fun h59 => ctx.cL74 (r4399 m) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_first h53) (Seeds.swap_first h59) (Seeds.swap_last h7) h42)

theorem t4530 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h103 : W103 m) (h117 : W117 m) (h123 : W123 m) (h162 : W162 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL96 (r87 m) (Seeds.swap_last h42) h32 h28 h38 (Seeds.swap_first h117) h103)
    (fun h33 => ctx.cL97 (r783 m) (Seeds.swap_first h42) h28 h33 h38 h162 h117 h103)
    (fun h34 => ctx.cL18 (r1089 m) h28 h34 h117)
    (fun h35 => ctx.cL98 (r783 m) (Seeds.swap_first h42) h28 (Seeds.swap_last (Seeds.swap_first h35)) h38 h117 h103)

theorem t4531 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h86 : W86 m) (h103 : W103 m) (h123 : W123 m) (h145 : W145 m) (h162 : W162 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r473 m) (Seeds.swap_last h103) (Seeds.swap_last h114))
    (fun h115 => t4529 ctx m h7 h21 h38 h42 h53 h86 h115 h145)
    (fun h116 => ctx.cL1 (r683 m) (Seeds.swap_last h86) h116)
    (fun h117 => t4530 ctx m h7 h28 h38 h42 h103 h117 h123 h162)
    (fun h118 => ctx.cL1 (r3485 m) h53 h118)
    (fun h119 => ctx.cL99 (r4801 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last (Seeds.swap_first h119)) (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_last h21) (Seeds.swap_last h7) h42)

theorem t4532 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h86 : W86 m) (h103 : W103 m) (h115 : W115 m) (h165 : W165 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL1 (r581 m) (Seeds.swap_last h55) (Seeds.swap_last h115))
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL94 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h86 h42 h57 h115)
    (fun h58 => ctx.cL101 (r783 m) (Seeds.swap_first h42) h28 h58 h38 (Seeds.swap_first h165) h115)
    (fun h59 => ctx.cL102 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_first h165) (Seeds.swap_last h59) (Seeds.swap_first h103))

theorem t4533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h117 : W117 m) : False :=
  branch16 m
    (fun h96 => ctx.cL0 (r807 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r425 m) h97 h103)
    (fun h98 => ctx.cL105 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) h33 h38 (Seeds.swap_last h98) (Seeds.swap_first h103))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL106 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h16 h7 (Seeds.swap_last (Seeds.swap_first h42)) h65 h100)
    (fun h101 => ctx.cL1 (r3377 m) h101 h117)

theorem t4534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h117 : W117 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL104 m h0 h7 h16 h28 h31 h42 h65)
    (fun h32 => ctx.cL96 (r87 m) (Seeds.swap_last h42) h32 h28 h38 (Seeds.swap_first h117) h103)
    (fun h33 => t4533 ctx m h0 h7 h16 h28 h33 h38 h42 h53 h65 h103 h117)
    (fun h34 => ctx.cL18 (r1089 m) h28 h34 h117)
    (fun h35 => ctx.cL98 (r783 m) (Seeds.swap_first h42) h28 (Seeds.swap_last (Seeds.swap_first h35)) h38 h117 h103)

theorem t4535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h117 : W117 m) (h145 : W145 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r75 m) (Seeds.swap_last h12) (Seeds.swap_last h42))
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL103 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h86 h42 h117)
    (fun h15 => ctx.cL1 (r857 m) h15 h21)
    (fun h16 => t4534 ctx m h0 h7 h16 h28 h38 h42 h53 h65 h103 h117)
    (fun h17 => ctx.cL107 (r3505 m) (Seeds.swap_last h53) (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last h7) (Seeds.swap_first h42) (Seeds.swap_last h17))

theorem t4536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h145 : W145 m) (h165 : W165 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r473 m) (Seeds.swap_last h103) (Seeds.swap_last h114))
    (fun h115 => t4532 ctx m h7 h21 h28 h38 h42 h53 h86 h103 h115 h165)
    (fun h116 => ctx.cL1 (r683 m) (Seeds.swap_last h86) h116)
    (fun h117 => t4535 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h86 h103 h117 h145)
    (fun h118 => ctx.cL1 (r3485 m) h53 h118)
    (fun h119 => ctx.cL99 (r4801 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last (Seeds.swap_first h119)) (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_last h21) (Seeds.swap_last h7) h42)

theorem t4537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h86 : W86 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h145 : W145 m) : False :=
  branch27 m
    (fun h162 => t4531 ctx m h7 h21 h28 h38 h42 h53 h86 h103 h123 h145 h162)
    (fun h163 => ctx.cL1 (r1185 m) (Seeds.swap_last h145) (Seeds.swap_last h163))
    (fun h164 => ctx.cL100 (r4524 m) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h38) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last h72) h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h65))
    (fun h165 => t4536 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h86 h103 h145 h165)
    (fun h166 => ctx.cL1 (r2793 m) h137 h166)
    (fun h167 => ctx.cL20 (r3053 m) (Seeds.swap_last (Seeds.swap_first h28)) h167 h38)

theorem t4538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h86 : W86 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r939 m) (Seeds.swap_last h21) (Seeds.swap_last h144))
    (fun h145 => t4537 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h72 h86 h103 h123 h137 h145)
    (fun h146 => ctx.cL20 (r173 m) (Seeds.swap_last h7) h86 h146)
    (fun h147 => ctx.cL108 (r1 m) h0 h7 h28 h38 h53 h65 h86 h147)
    (fun h148 => ctx.cL0 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) h148)
    (fun h149 => ctx.cL20 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) (Seeds.swap_last h149))

theorem t4539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h86 : W86 m) (h103 : W103 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h133 => ctx.cL93 (r1580 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h133 (Seeds.swap_last (Seeds.swap_first h53)) h38 h28)
    (fun h134 => ctx.cL0 (r29 m) (Seeds.swap_last h0) h38 (Seeds.swap_last h134))
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => ctx.cL20 (r29 m) (Seeds.swap_last h0) h38 h136)
    (fun h137 => t4538 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h72 h86 h103 h123 h137)

theorem t4540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h86 : W86 m) (h123 : W123 m) : False :=
  branch17 m
    (fun h102 => ctx.cL92 (r348 m) (Seeds.swap_last h102) (Seeds.swap_last h38) h72 (Seeds.swap_first h28) (Seeds.swap_last h86) h21 (Seeds.swap_last h7))
    (fun h103 => t4539 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h72 h86 h103 h123)
    (fun h104 => ctx.cL1 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL109 (r1 m) h0 h7 h21 h28 h38 h53 h72 h106)
    (fun h107 => ctx.cL20 (r4371 m) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_first h107) h28)

theorem t4541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h123 : W123 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r225 m) (Seeds.swap_last h72) (Seeds.swap_last h84))
    (fun h85 => ctx.cL91 (r1 m) h0 h7 h28 h38 h85 h123)
    (fun h86 => t4540 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h72 h86 h123)
    (fun h87 => ctx.cL20 (r3481 m) h53 (Seeds.swap_last (Seeds.swap_first h87)) (Seeds.swap_last h21))
    (fun h88 => ctx.cL110 (r1450 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h0 h88 h123 h28 h38)
    (fun h89 => ctx.cL1 (r3481 m) h53 h89)

theorem t4542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch12 m
    (fun h72 => t4541 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h72 h123)
    (fun h73 => ctx.cL111 (r724 m) (Seeds.swap_first h0) h21 h28 (Seeds.swap_last (Seeds.swap_first h53)) h73 h65)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL112 (r1450 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h75 h123 h28 h38)
    (fun h76 => ctx.cL113 (r1 m) h0 h7 h21 h28 h76 h123)
    (fun h77 => ctx.cL114 (r1 m) h0 h7 h28 h38 h53 h77)

theorem t4543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h75 : W75 m) (h127 : W127 m) (h136 : W136 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.cL123 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h16) h136 h127 (Seeds.swap_last h35) (Seeds.swap_first h66))
    (fun h67 => ctx.cL0 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h127))
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL1 (r1697 m) h69 h75)
    (fun h70 => ctx.cL124 m h0 h7 h16 h28 h42 h70 h158)
    (fun h71 => ctx.cL20 (r723 m) (Seeds.swap_first h0) h16 h71)

theorem t4544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h28 : W28 m) (h35 : W35 m) (h39 : W39 m) (h42 : W42 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) (h136 : W136 m) (h146 : W146 m) (h158 : W158 m) (h165 : W165 m) : False :=
  branch21 m
    (fun h126 => ctx.cL122 m h0 h7 h16 h28 h35 h65 h126)
    (fun h127 => t4543 ctx m h0 h7 h16 h21 h28 h35 h42 h75 h127 h136 h158)
    (fun h128 => ctx.cL1 (r1257 m) (Seeds.swap_last h128) h158)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL125 (r3745 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h35)) h21 h136 h39)
    (fun h131 => ctx.cL126 (r4479 m) (Seeds.swap_first h146) (Seeds.swap_first h136) (Seeds.swap_last (Seeds.swap_first h165)) h123 h131 (Seeds.swap_last h158))

theorem t4545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h104 : W104 m) (h123 : W123 m) (h136 : W136 m) (h146 : W146 m) (h158 : W158 m) (h165 : W165 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL104 m h0 h7 h16 h28 h31 h42 h65)
    (fun h32 => ctx.cL121 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h158) h32 (Seeds.swap_last h104))
    (fun h33 => ctx.cL1 (r977 m) h33 h39)
    (fun h34 => ctx.cL1 (r1251 m) (Seeds.swap_last h34) h158)
    (fun h35 => t4544 ctx m h0 h7 h16 h21 h28 h35 h39 h42 h65 h75 h123 h136 h146 h158 h165)

theorem t4546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h104 : W104 m) (h123 : W123 m) (h136 : W136 m) (h146 : W146 m) (h158 : W158 m) (h165 : W165 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r75 m) (Seeds.swap_last h12) (Seeds.swap_last h42))
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL120 m h0 h7 h14 h28 h123 h158)
    (fun h15 => ctx.cL1 (r857 m) h15 h21)
    (fun h16 => t4545 ctx m h0 h7 h16 h21 h28 h39 h42 h53 h65 h75 h104 h123 h136 h146 h158 h165)
    (fun h17 => ctx.cL127 (r126 m) h7 h0 h17 h28 h123 (Seeds.swap_last h158))

theorem t4547 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h104 : W104 m) (h123 : W123 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL20 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 h32)
    (fun h33 => ctx.cL1 (r977 m) h33 h39)
    (fun h34 => ctx.cL0 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 (Seeds.swap_last h34))
    (fun h35 => ctx.cL129 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) h161 (Seeds.swap_last h35) h39 (Seeds.swap_last h104))

theorem t4548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h104 : W104 m) (h123 : W123 m) (h136 : W136 m) (h146 : W146 m) (h165 : W165 m) : False :=
  branch26 m
    (fun h156 => ctx.cL35 (r60 m) h42 h7 h156 h123)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => t4546 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h104 h123 h136 h146 h158 h165)
    (fun h159 => ctx.cL1 (r2561 m) h159 h165)
    (fun h160 => ctx.cL128 m h0 h7 h28 h123 h160)
    (fun h161 => t4547 ctx m h7 h28 h39 h42 h53 h104 h123 h161)

theorem t4549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h104 : W104 m) (h123 : W123 m) (h136 : W136 m) (h146 : W146 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1059 m) (Seeds.swap_last h39) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => ctx.cL1 (r1401 m) (Seeds.swap_last h146) (Seeds.swap_last h164))
    (fun h165 => t4548 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h104 h123 h136 h146 h165)
    (fun h166 => ctx.cL0 (r1715 m) h123 (Seeds.swap_last h136) h166)
    (fun h167 => ctx.cL20 (r1715 m) h123 (Seeds.swap_last h136) (Seeds.swap_last h167))

theorem t4550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) (h136 : W136 m) (h146 : W146 m) (h191 : W191 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h102)
    (fun h103 => ctx.cL119 (r938 m) (Seeds.swap_last h21) h146 (Seeds.swap_first h7) (Seeds.swap_last h39) (Seeds.swap_last h103))
    (fun h104 => t4549 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h104 h123 h136 h146)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL130 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 (Seeds.swap_last (Seeds.swap_first h53)) h146 h106)
    (fun h107 => ctx.cL1 (r3555 m) (Seeds.swap_last h107) (Seeds.swap_last h191))

theorem t4551 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h101 : W101 m) (h103 : W103 m) (h123 : W123 m) (h147 : W147 m) (h164 : W164 m) (h191 : W191 m) : False :=
  branch26 m
    (fun h156 => ctx.cL25 (r3225 m) (Seeds.swap_last (Seeds.swap_first h147)) h191 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h164)) h156)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL0 (r1131 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h101))
    (fun h159 => ctx.cL136 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h101) (Seeds.swap_first h103) (Seeds.swap_first h42) (Seeds.swap_first h39))
    (fun h160 => ctx.cL137 (r4153 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h42) (Seeds.swap_first h103) h53 (Seeds.swap_first h39))
    (fun h161 => ctx.cL1 (r3433 m) (Seeds.swap_last h101) (Seeds.swap_last h161))

theorem t4552 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h123 : W123 m) (h147 : W147 m) (h164 : W164 m) (h191 : W191 m) : False :=
  branch16 m
    (fun h96 => ctx.cL133 (r4827 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last h39) h96)
    (fun h97 => ctx.cL1 (r425 m) h97 h103)
    (fun h98 => ctx.cL134 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h164) h39 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL135 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h164) h39 (Seeds.swap_last h100) (Seeds.swap_first h103))
    (fun h101 => t4551 ctx m h28 h39 h42 h53 h101 h103 h123 h147 h164 h191)

theorem t4553 (ctx : Inputs G) (m : Model G) (h21 : W21 m) (h32 : W32 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h81 : W81 m) (h86 : W86 m) (h106 : W106 m) (h136 : W136 m) (h191 : W191 m) : False :=
  branch15 m
    (fun h90 => ctx.cL140 (r2071 m) h136 (Seeds.swap_last (Seeds.swap_first h21)) (Seeds.swap_last (Seeds.swap_first h90)) (Seeds.swap_last h39) h32)
    (fun h91 => ctx.cL141 (r641 m) h86 (Seeds.swap_last h91) h75 (Seeds.swap_first h106) h81 (Seeds.swap_first h65))
    (fun h92 => ctx.cL1 (r641 m) h86 h92)
    (fun h93 => ctx.cL142 (r4885 m) (Seeds.swap_last (Seeds.swap_first h191)) (Seeds.swap_last (Seeds.swap_first h106)) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last (Seeds.swap_first h75)) (Seeds.swap_last h93) (Seeds.swap_first h81))
    (fun h94 => ctx.cL18 (r1816 m) h81 h94 h53)
    (fun h95 => ctx.cL143 (r784 m) (Seeds.swap_first h42) (Seeds.swap_last h53) h21 (Seeds.swap_first h81) h95)

theorem t4554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h32 : W32 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h106 : W106 m) (h123 : W123 m) (h136 : W136 m) (h147 : W147 m) (h191 : W191 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL138 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h42 h0 h32)
    (fun h80 => ctx.cL139 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h147 h86 h80 (Seeds.swap_first h42))
    (fun h81 => t4553 ctx m h21 h32 h39 h42 h53 h65 h75 h81 h86 h106 h136 h191)
    (fun h82 => ctx.cL144 (r782 m) (Seeds.swap_first h42) h28 h7 h32 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h123) (Seeds.swap_first h82))
    (fun h83 => ctx.cL145 m h0 h7 h28 h83 h123)

theorem t4555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h39 : W39 m) (h53 : W53 m) (h106 : W106 m) (h123 : W123 m) (h147 : W147 m) (h164 : W164 m) (h191 : W191 m) : False :=
  branch26 m
    (fun h156 => ctx.cL25 (r3225 m) (Seeds.swap_last (Seeds.swap_first h147)) h191 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h164)) h156)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL1 (r1251 m) (Seeds.swap_last h34) h158)
    (fun h159 => ctx.cL146 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h53) (Seeds.swap_last h106) (Seeds.swap_last h34) h39)
    (fun h160 => ctx.cL128 m h0 h7 h28 h123 h160)
    (fun h161 => ctx.cL0 (r3051 m) (Seeds.swap_last (Seeds.swap_first h28)) h161 (Seeds.swap_last h34))

theorem t4556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h106 : W106 m) (h123 : W123 m) (h136 : W136 m) (h147 : W147 m) (h164 : W164 m) (h191 : W191 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => t4554 ctx m h0 h7 h21 h28 h32 h39 h42 h53 h65 h75 h86 h106 h123 h136 h147 h191)
    (fun h33 => ctx.cL1 (r977 m) h33 h39)
    (fun h34 => t4555 ctx m h0 h7 h28 h34 h39 h53 h106 h123 h147 h164 h191)
    (fun h35 => ctx.cL147 (r4827 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h106)) (Seeds.swap_last h39) (Seeds.swap_first h42) (Seeds.swap_last h35))

theorem t4557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h123 : W123 m) (h136 : W136 m) (h147 : W147 m) (h164 : W164 m) (h191 : W191 m) : False :=
  branch17 m
    (fun h102 => ctx.cL132 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h21 h7 (Seeds.swap_last h102) h86)
    (fun h103 => t4552 ctx m h28 h39 h42 h53 h65 h103 h123 h147 h164 h191)
    (fun h104 => ctx.cL1 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => t4556 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h86 h106 h123 h136 h147 h164 h191)
    (fun h107 => ctx.cL1 (r3555 m) (Seeds.swap_last h107) (Seeds.swap_last h191))

theorem t4558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h123 : W123 m) (h136 : W136 m) (h147 : W147 m) (h191 : W191 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1059 m) (Seeds.swap_last h39) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1133 m) (Seeds.swap_last h28) h163)
    (fun h164 => t4557 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h86 h123 h136 h147 h164 h191)
    (fun h165 => ctx.cL0 (r1845 m) h147 (Seeds.swap_last h123) (Seeds.swap_first h165))
    (fun h166 => ctx.cL0 (r1715 m) h123 (Seeds.swap_last h136) h166)
    (fun h167 => ctx.cL20 (r1715 m) h123 (Seeds.swap_last h136) (Seeds.swap_last h167))

theorem t4559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) (h136 : W136 m) (h147 : W147 m) (h191 : W191 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL131 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h21 (Seeds.swap_last (Seeds.swap_first h53)) h147 h85)
    (fun h86 => t4558 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h86 h123 h136 h147 h191)
    (fun h87 => ctx.cL0 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) h87)
    (fun h88 => ctx.cL148 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h21 h7 h147 h88)
    (fun h89 => ctx.cL20 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h89)))

theorem t4560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) (h136 : W136 m) (h191 : W191 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r939 m) (Seeds.swap_last h21) (Seeds.swap_last h144))
    (fun h145 => ctx.cL118 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h7 (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h123) h145)
    (fun h146 => t4550 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h123 h136 h146 h191)
    (fun h147 => t4559 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h123 h136 h147 h191)
    (fun h148 => ctx.cL1 (r2073 m) h136 h148)
    (fun h149 => ctx.cL1 (r3537 m) (Seeds.swap_last h149) h191)

theorem t4561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) (h136 : W136 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => ctx.cL116 (r1580 m) (Seeds.swap_first h21) (Seeds.swap_first h7) h123 (Seeds.swap_last h187) (Seeds.swap_last (Seeds.swap_first h53)) h39)
    (fun h188 => ctx.cL1 (r2097 m) (Seeds.swap_last h136) h188)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL117 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h7 (Seeds.swap_last (Seeds.swap_first h53)) h190)
    (fun h191 => t4560 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h123 h136 h191)

theorem t4562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h123 : W123 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h133 => ctx.cL1 (r1057 m) (Seeds.swap_last h39) (Seeds.swap_last h133))
    (fun h134 => ctx.cL115 (r1 m) h0 h7 h28 h123 h134)
    (fun h135 => ctx.cL1 (r1715 m) h123 h135)
    (fun h136 => t4561 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h123 h136)
    (fun h137 => ctx.cL149 (r748 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h28 h21 h7 (Seeds.swap_last (Seeds.swap_first h53)) h137 h65)

theorem t4563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch12 m
    (fun h72 => ctx.cL20 (r1543 m) (Seeds.swap_last (Seeds.swap_first h72)) (Seeds.swap_first h21) (Seeds.swap_first h39))
    (fun h73 => ctx.cL20 (r2263 m) (Seeds.swap_last (Seeds.swap_first h73)) (Seeds.swap_first h39) (Seeds.swap_first h21))
    (fun h74 => ctx.cL88 (r1 m) h0 h7 h28 h74 h123)
    (fun h75 => t4562 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h75 h123)
    (fun h76 => ctx.cL20 (r2047 m) h76 (Seeds.swap_last (Seeds.swap_first h21)) (Seeds.swap_last (Seeds.swap_first h39)))
    (fun h77 => ctx.cL20 (r2767 m) h77 (Seeds.swap_last (Seeds.swap_first h39)) (Seeds.swap_last (Seeds.swap_first h21)))

theorem t4564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL18 (r1447 m) (Seeds.swap_first h7) h123 h37)
    (fun h38 => t4542 ctx m h0 h7 h21 h28 h38 h42 h53 h65 h123)
    (fun h39 => t4563 ctx m h0 h7 h21 h28 h39 h42 h53 h65 h123)
    (fun h40 => ctx.cL0 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) h40)
    (fun h41 => ctx.cL20 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) (Seeds.swap_last h41))

theorem t4565 (ctx : Inputs G) (m : Model G) (h22 : W22 m) (h32 : W32 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h100 : W100 m) (h164 : W164 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL157 (r4525 m) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h38) (Seeds.swap_last h57) h32 (Seeds.swap_last h100))
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL0 (r3611 m) (Seeds.swap_first h32) h59 h38)

theorem t4566 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h32 : W32 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h123 : W123 m) (h164 : W164 m) : False :=
  branch16 m
    (fun h96 => ctx.cL18 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) h96)
    (fun h97 => ctx.cL1 (r425 m) h97 h103)
    (fun h98 => ctx.cL1 (r531 m) (Seeds.swap_last h32) h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => t4565 ctx m h22 h32 h38 h42 h53 h100 h164)
    (fun h101 => ctx.cL20 (r3651 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28)

theorem t4567 (ctx : Inputs G) (m : Model G) (h22 : W22 m) (h28 : W28 m) (h33 : W33 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h103 : W103 m) (h164 : W164 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1 (r89 m) (Seeds.swap_last h42) h54)
    (fun h55 => ctx.cL158 (r89 m) (Seeds.swap_last h42) h55 h33 h38 (Seeds.swap_last h103) (Seeds.swap_last h164))
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL159 (r809 m) (Seeds.swap_last (Seeds.swap_first h42)) h57 h33 h28 h38 (Seeds.swap_last h164) (Seeds.swap_last h103))
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL160 (r2989 m) (Seeds.swap_last (Seeds.swap_first h103)) h53 h42 (Seeds.swap_first h59) (Seeds.swap_first h33))

theorem t4568 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h123 : W123 m) (h164 : W164 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => t4566 ctx m h7 h22 h28 h32 h38 h42 h53 h65 h103 h123 h164)
    (fun h33 => t4567 ctx m h22 h28 h33 h38 h42 h53 h103 h164)
    (fun h34 => ctx.cL161 (r783 m) (Seeds.swap_first h42) h28 h34 h38 (Seeds.swap_last h164) h103)
    (fun h35 => ctx.cL162 (r783 m) (Seeds.swap_first h42) h28 (Seeds.swap_last (Seeds.swap_first h35)) h38 (Seeds.swap_last h164) h103)

theorem t4569 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h33 : W33 m) (h38 : W38 m) (h65 : W65 m) (h72 : W72 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h158 : W158 m) (h165 : W165 m) (h187 : W187 m) : False :=
  branch21 m
    (fun h126 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h127 => ctx.cL1 (r1033 m) (Seeds.swap_last h33) (Seeds.swap_last h127))
    (fun h128 => ctx.cL1 (r1257 m) (Seeds.swap_last h128) h158)
    (fun h129 => ctx.cL1 (r1713 m) h123 h129)
    (fun h130 => ctx.cL166 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h38 h22 h130 h137 h72)
    (fun h131 => ctx.cL167 (r1869 m) h187 (Seeds.swap_last h123) (Seeds.swap_first h144) (Seeds.swap_last h137) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h165)) (Seeds.swap_last h158))

theorem t4570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h158 : W158 m) (h165 : W165 m) (h187 : W187 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL18 (r1446 m) (Seeds.swap_first h7) h123 h31)
    (fun h32 => ctx.cL164 (r2989 m) (Seeds.swap_last (Seeds.swap_first h103)) h53 (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h165)) (Seeds.swap_last h38) (Seeds.swap_last h32))
    (fun h33 => t4569 ctx m h0 h7 h22 h33 h38 h65 h72 h123 h137 h144 h158 h165 h187)
    (fun h34 => ctx.cL1 (r1251 m) (Seeds.swap_last h34) h158)
    (fun h35 => ctx.cL168 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h158) (Seeds.swap_last h35) h38 (Seeds.swap_first h103))

theorem t4571 (ctx : Inputs G) (m : Model G) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h161 : W161 m) (h165 : W165 m) (h187 : W187 m) : False :=
  branch34 m
    (fun h204 => ctx.cL1 (r2627 m) (Seeds.swap_last h165) (Seeds.swap_last h204))
    (fun h205 => ctx.cL169 (r1869 m) h187 (Seeds.swap_last h123) (Seeds.swap_first h144) (Seeds.swap_last h137) (Seeds.swap_last (Seeds.swap_first h165)) h205 (Seeds.swap_last h161))
    (fun h206 => ctx.cL103 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) h161 (Seeds.swap_first h103) h206)
    (fun h207 => ctx.cL1 (r3443 m) (Seeds.swap_last h161) h207)
    (fun h208 => ctx.cL170 (r3347 m) (Seeds.swap_last (Seeds.swap_first h165)) h208 (Seeds.swap_first h187) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h123)) h144 h137)
    (fun h209 => ctx.cL171 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) h161 h38 (Seeds.swap_first h103) (Seeds.swap_last h209))

theorem t4572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h165 : W165 m) (h187 : W187 m) : False :=
  branch26 m
    (fun h156 => ctx.cL163 (r2344 m) (Seeds.swap_first h156) h165 (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_first h42) (Seeds.swap_last h53))
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => t4570 ctx m h0 h7 h22 h28 h38 h42 h53 h65 h72 h103 h123 h137 h144 h158 h165 h187)
    (fun h159 => ctx.cL1 (r2561 m) h159 h165)
    (fun h160 => ctx.cL128 m h0 h7 h28 h123 h160)
    (fun h161 => t4571 ctx m h28 h38 h42 h53 h103 h123 h137 h144 h161 h165 h187)

theorem t4573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h38 : W38 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h187 : W187 m) : False :=
  branch27 m
    (fun h162 => ctx.cL0 (r1629 m) (Seeds.swap_first h144) h123 h162)
    (fun h163 => ctx.cL0 (r1191 m) (Seeds.swap_last h163) h144 (Seeds.swap_last (Seeds.swap_first h187)))
    (fun h164 => t4568 ctx m h7 h22 h28 h38 h42 h53 h65 h103 h123 h164)
    (fun h165 => t4572 ctx m h0 h7 h22 h28 h38 h42 h53 h65 h72 h103 h123 h137 h144 h165 h187)
    (fun h166 => ctx.cL1 (r2793 m) h137 h166)
    (fun h167 => ctx.cL20 (r3053 m) (Seeds.swap_last (Seeds.swap_first h28)) h167 h38)

theorem t4574 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h101 : W101 m) (h103 : W103 m) (h123 : W123 m) : False :=
  branch26 m
    (fun h156 => ctx.cL35 (r60 m) h42 h7 h156 h123)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL0 (r1131 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h101))
    (fun h159 => ctx.cL136 (r3277 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h101) (Seeds.swap_first h103) (Seeds.swap_first h42) (Seeds.swap_first h39))
    (fun h160 => ctx.cL137 (r4153 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h42) (Seeds.swap_first h103) h53 (Seeds.swap_first h39))
    (fun h161 => ctx.cL1 (r3433 m) (Seeds.swap_last h101) (Seeds.swap_last h161))

theorem t4575 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h123 : W123 m) (h164 : W164 m) : False :=
  branch16 m
    (fun h96 => ctx.cL133 (r4827 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last h39) h96)
    (fun h97 => ctx.cL1 (r425 m) h97 h103)
    (fun h98 => ctx.cL134 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h164) h39 (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL135 (r1089 m) h28 (Seeds.swap_first h42) (Seeds.swap_last h53) (Seeds.swap_last h164) h39 (Seeds.swap_last h100) (Seeds.swap_first h103))
    (fun h101 => t4574 ctx m h7 h28 h39 h42 h53 h101 h103 h123)

theorem t4576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h103 : W103 m) (h123 : W123 m) (h165 : W165 m) : False :=
  branch26 m
    (fun h156 => ctx.cL35 (r60 m) h42 h7 h156 h123)
    (fun h157 => ctx.cL1 (r1131 m) (Seeds.swap_last h28) h157)
    (fun h158 => ctx.cL172 (r3053 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h165) (Seeds.swap_last h158) (Seeds.swap_last h53) (Seeds.swap_first h42) (Seeds.swap_first h103) h39)
    (fun h159 => ctx.cL1 (r2561 m) h159 h165)
    (fun h160 => ctx.cL128 m h0 h7 h28 h123 h160)
    (fun h161 => ctx.cL173 (r3483 m) h53 (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last (Seeds.swap_first h165)) h42 h161 (Seeds.swap_last h39))

theorem t4577 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h39 : W39 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h187 : W187 m) : False :=
  branch27 m
    (fun h162 => ctx.cL0 (r1629 m) (Seeds.swap_first h144) h123 h162)
    (fun h163 => ctx.cL0 (r1191 m) (Seeds.swap_last h163) h144 (Seeds.swap_last (Seeds.swap_first h187)))
    (fun h164 => t4575 ctx m h7 h28 h39 h42 h53 h65 h103 h123 h164)
    (fun h165 => t4576 ctx m h0 h7 h28 h39 h42 h53 h103 h123 h165)
    (fun h166 => ctx.cL1 (r2793 m) h137 h166)
    (fun h167 => ctx.cL1 (r3507 m) (Seeds.swap_last h53) h167)

theorem t4578 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) (h187 : W187 m) : False :=
  branch6 m
    (fun h36 => ctx.cL0 (r765 m) (Seeds.swap_first h36) h28 h103)
    (fun h37 => ctx.cL156 (r1 m) h0 h7 h22 h37 h53 h65 h72)
    (fun h38 => t4573 ctx m h0 h7 h22 h28 h38 h42 h53 h65 h72 h103 h123 h137 h144 h187)
    (fun h39 => t4577 ctx m h0 h7 h28 h39 h42 h53 h65 h103 h123 h137 h144 h187)
    (fun h40 => ctx.cL0 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) h40)
    (fun h41 => ctx.cL20 (r3011 m) (Seeds.swap_first h28) (Seeds.swap_last h53) (Seeds.swap_last h41))

theorem t4579 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h88 : W88 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) (h144 : W144 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1739 m) (Seeds.swap_last h123) h186)
    (fun h187 => t4578 ctx m h0 h7 h22 h28 h42 h53 h65 h72 h103 h123 h137 h144 h187)
    (fun h188 => ctx.cL1 (r2115 m) (Seeds.swap_last h88) (Seeds.swap_last h188))
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL1 (r2817 m) (Seeds.swap_last h137) h190)
    (fun h191 => ctx.cL20 (r3565 m) (Seeds.swap_last h191) (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last (Seeds.swap_first h72)))

theorem t4580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h22 : W22 m) (h28 : W28 m) (h42 : W42 m) (h53 : W53 m) (h65 : W65 m) (h72 : W72 m) (h88 : W88 m) (h103 : W103 m) (h123 : W123 m) (h137 : W137 m) : False :=
  branch24 m
    (fun h144 => t4579 ctx m h0 h7 h22 h28 h42 h53 h65 h72 h88 h103 h123 h137 h144)
    (fun h145 => ctx.cL174 (r1 m) h0 h7 h22 h28 h53 h65 h72 h145)
    (fun h146 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h147 => ctx.cL175 (r3010 m) (Seeds.swap_first h28) (Seeds.swap_last h53) (Seeds.swap_last h7) (Seeds.swap_first h147) (Seeds.swap_first h65) h22 h72)
    (fun h148 => ctx.cL0 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) h148)
    (fun h149 => ctx.cL20 (r2435 m) (Seeds.swap_first h123) (Seeds.swap_last h137) (Seeds.swap_last h149))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t4499 ctx, t4528 ctx, t4564 ctx, t4580 ctx⟩

end SevenDirections.Checked.B57
