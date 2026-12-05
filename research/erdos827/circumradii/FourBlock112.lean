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

/-! Conditional deductions for the seven-point chord proof, block 113. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B112

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL150 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → False
  cL104 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W65 m → False
  cL187 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W120 m → W130 m → False
  cL221 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W101 m → W120 m → W184 m → False
  cL58 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W66 m → W96 m → W129 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL438 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W157 m → False
  cL686 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W120 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL354 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W98 m → W120 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL370 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W121 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  cL486 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W79 m → W160 m → False
  cL519 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W83 m → W126 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL587 : ∀ m : Model G, W0 m → W7 m → W32 m → W126 m → W143 m → W180 m → False
  cL607 : ∀ m : Model G, W0 m → W7 m → W121 m → W143 m → W160 m → W180 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL595 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W43 m → W130 m → False
  cL508 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W45 m → W122 m → W138 m → False
  cL434 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W82 m → W97 m → False
  cL703 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W70 m → W79 m → False
  cL534 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W79 m → W127 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL988 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W47 m → False
  cL718 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W97 m → False
  cL803 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W69 m → W185 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL872 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W100 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL805 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W126 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL789 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W126 m → False
  cL906 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W130 m → W185 m → False
  cL1040 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W139 m → W183 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL926 : ∀ m : Model G, W0 m → W7 m → W27 m → W43 m → W129 m → W140 m → False
  cL883 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W159 m → False
  cL961 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W141 m → W159 m → False
  cL917 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W120 m → W130 m → False
  cL968 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W101 m → W126 m → False
  cL1024 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W120 m → W131 m → False
  cL778 : ∀ m : Model G, W0 m → W7 m → W29 m → W101 m → W141 m → W160 m → False
  ct8763 : ∀ m : Model G, W0 m → W7 m → W15 m → W32 m → W46 m → W70 m → W124 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL768 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W70 m → W124 m → False
  cL879 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W81 m → W126 m → False
  cL936 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W124 m → W159 m → False
  cL1010 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W82 m → W161 m → False
  cL830 : ∀ m : Model G, W0 m → W7 m → W33 m → W42 m → W67 m → W122 m → False
  cL797 : ∀ m : Model G, W0 m → W7 m → W33 m → W66 m → W101 m → W125 m → False
  cL786 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W67 m → W124 m → False
  cL802 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W124 m → W129 m → False
  cL720 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W124 m → W182 m → False
  cL777 : ∀ m : Model G, W0 m → W7 m → W34 m → W129 m → W159 m → W185 m → False
  cL974 : ∀ m : Model G, W0 m → W7 m → W35 m → W44 m → W66 m → W124 m → False
  cL860 : ∀ m : Model G, W0 m → W7 m → W42 m → W126 m → W143 m → W180 m → False
  cL869 : ∀ m : Model G, W0 m → W7 m → W43 m → W120 m → W140 m → W156 m → False
  cL855 : ∀ m : Model G, W0 m → W7 m → W43 m → W121 m → W130 m → W139 m → False
  cL1039 : ∀ m : Model G, W0 m → W7 m → W43 m → W122 m → W129 m → W140 m → False
  ct8837 : ∀ m : Model G, W0 m → W7 m → W31 m → W46 m → W98 m → W120 m → W160 m → False
  ct8838 : ∀ m : Model G, W0 m → W7 m → W33 m → W46 m → W83 m → W98 m → W120 m → W139 m → W160 m → False

theorem t8764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h46 : W46 m) (h70 : W70 m) (h124 : W124 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.ct8763 m h0 h7 h15 h32 h46 h70 h124)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h46 : W46 m) (h70 : W70 m) (h124 : W124 m) : False :=
  t8764 ctx m h0 h7 h32 h46 h70 h124

theorem t8765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r635 m) h81 (Seeds.swap_first h126) (Seeds.swap_first h157))
    (fun h158 => Seeds.unit66 (r31 m) (Seeds.swap_first h81) h126 h158 h47)
    (fun h159 => ctx.cL686 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h126) (Seeds.swap_last h159) (Seeds.swap_first h0))
    (fun h160 => ctx.cL607 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) h47 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h160)) h32)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL347 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h47)) h25 (Seeds.swap_last h81))
    (fun h26 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h27 => t8765 ctx m h0 h7 h16 h27 h32 h47 h81 h126)
    (fun h28 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h29 => ctx.cL20 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) h29)

theorem t8767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t8766 ctx m h0 h7 h16 h32 h47 h81 h126 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h81 : W81 m) (h126 : W126 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL14 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => t8767 ctx m h0 h7 h16 h32 h47 h81 h126)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h81 : W81 m) (h126 : W126 m) : False :=
  t8768 ctx m h0 h7 h32 h47 h81 h126

theorem t8769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL297 (r3386 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h159)) h138 (Seeds.swap_last h7) (Seeds.swap_first h32) (Seeds.swap_last h127))
    (fun h139 => ctx.cL906 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) h127 (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h47 : W47 m) (h124 : W124 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h127 => t8769 ctx m h0 h7 h16 h32 h47 h124 h127 h159)
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => ctx.cL429 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h159) (Seeds.swap_first h0) h124)

theorem t8771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h124 : W124 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL872 (r722 m) (Seeds.swap_first h0) h15 h7 h32 h124 h159)
    (fun h16 => t8770 ctx m h0 h7 h16 h32 h47 h124 h159)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h124 : W124 m) (h159 : W159 m) : False :=
  t8771 ctx m h0 h7 h32 h47 h124 h159

theorem t8772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h71 : W71 m) (h82 : W82 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL1040 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 (Seeds.swap_last (Seeds.swap_first h71)) h32 h161)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem L1010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h71 : W71 m) (h82 : W82 m) (h161 : W161 m) : False :=
  t8772 ctx m h0 h7 h32 h71 h82 h161

theorem t8773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch21 m
    (fun h126 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL434 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h33) (Seeds.swap_first h130) (Seeds.swap_first h0) h25 h122)
    (fun h131 => Seeds.unit66 (r1503 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h25) h42 (Seeds.swap_last (Seeds.swap_first h16)))

theorem t8774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h62 : W62 m) (h67 : W67 m) (h122 : W122 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1615 m) (Seeds.swap_first h67) (Seeds.swap_first h42) (Seeds.swap_last h158) (Seeds.swap_last h131))
    (fun h159 => ctx.cL519 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h160 => ctx.cL140 (r126 m) h7 h0 h67 h122 h160)
    (fun h161 => Seeds.six31 (r2210 m) h42 (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h161) (Seeds.swap_last h7) (Seeds.swap_first h17) (Seeds.swap_first h33))

theorem t8775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h62 : W62 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch21 m
    (fun h126 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t8774 ctx m h0 h7 h17 h25 h33 h42 h62 h67 h122 h131)

theorem t8776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h62 : W62 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL387 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h67 h33)
    (fun h15 => ctx.cL20 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h33) (Seeds.swap_first h15))
    (fun h16 => t8773 ctx m h0 h7 h16 h25 h33 h42 h67 h122)
    (fun h17 => t8775 ctx m h0 h7 h17 h25 h33 h42 h62 h67 h122)

theorem t8777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t8776 ctx m h0 h7 h25 h33 h42 h62 h67 h122)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem t8778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h122 : W122 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8777 ctx m h0 h7 h25 h33 h42 h67 h122)
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => ctx.cL422 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last h122) h7 (Seeds.swap_last (Seeds.swap_first h67)))

theorem L830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h122 : W122 m) : False :=
  t8778 ctx m h0 h7 h33 h42 h67 h122

theorem t8779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL242 m h0 h7 h14 h33 h66 h101)
    (fun h15 => ctx.cL12 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h66)) h33)
    (fun h16 => ctx.cL866 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h130 h125 h184)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r925 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h180) (Seeds.swap_first h125))
    (fun h181 => ctx.cL16 (r3434 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t8779 ctx m h0 h7 h33 h66 h101 h125 h130 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t8781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL62 (r126 m) h7 h0 h66 h101 (Seeds.swap_last (Seeds.swap_first h125)) h129)
    (fun h130 => t8780 ctx m h0 h7 h26 h33 h66 h101 h125 h130)
    (fun h131 => ctx.cL883 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) h131 (Seeds.swap_last (Seeds.swap_first h0)) h125 h66 h7)

theorem t8782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => t8781 ctx m h0 h7 h26 h33 h66 h101 h125)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL16 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)) h66)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h66 : W66 m) (h101 : W101 m) (h125 : W125 m) : False :=
  t8782 ctx m h0 h7 h33 h66 h101 h125

theorem t8783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL165 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) h43 (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h63))
    (fun h157 => ctx.cL216 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_first h157) (Seeds.swap_first h43))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL597 (r126 m) h7 h0 h63 h34 h161)

theorem t8784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL438 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_first h43))
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => t8783 ctx m h0 h7 h34 h43 h63 h67 h124 h184)
    (fun h185 => ctx.cL900 m h0 h7 h34 h67 h185)

theorem t8785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t8784 ctx m h0 h7 h34 h43 h63 h67 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL448 (r276 m) h67 (Seeds.swap_last h0) h65 (Seeds.swap_first h34) (Seeds.swap_last h43))

theorem L786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h124 : W124 m) : False :=
  t8785 ctx m h0 h7 h34 h43 h67 h124

theorem t8786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL718 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47) h139)
    (fun h140 => ctx.cL703 (r722 m) (Seeds.swap_first h0) h15 h7 h34 h129 h124 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL988 m h0 h7 h14 h27 h34 h47)
    (fun h15 => t8786 ctx m h0 h7 h15 h27 h34 h47 h124 h129)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t8788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => t8787 ctx m h0 h7 h27 h34 h47 h124 h129)
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem L802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h129 : W129 m) : False :=
  t8788 ctx m h0 h7 h34 h47 h124 h129

theorem t8789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL715 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h124) h157 h15)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL448 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h15) (Seeds.swap_last h159) (Seeds.swap_first h182))
    (fun h160 => ctx.cL298 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h47) h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL988 m h0 h7 h14 h27 h34 h47)
    (fun h15 => t8789 ctx m h0 h7 h15 h27 h34 h47 h124 h182)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t8791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => t8790 ctx m h0 h7 h27 h34 h47 h124 h182)
    (fun h28 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h29 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem L720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h47 : W47 m) (h124 : W124 m) (h182 : W182 m) : False :=
  t8791 ctx m h0 h7 h34 h47 h124 h182

theorem t8792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h79 : W79 m) (h129 : W129 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.six33 (r198 m) h79 (Seeds.swap_last h129) (Seeds.swap_last h14) (Seeds.swap_last h159) (Seeds.swap_last h26) (Seeds.swap_first h185) (Seeds.swap_last h66))
    (fun h67 => ctx.cL900 m h0 h7 h34 h67 h185)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL370 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h159) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t8793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h34 : W34 m) (h129 : W129 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8792 ctx m h0 h7 h14 h26 h34 h79 h129 h159 h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r629 m) h81 h129 (Seeds.swap_first h159))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t8794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h129 : W129 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8793 ctx m h0 h7 h14 h26 h34 h129 h159 h185)
    (fun h15 => Seeds.five7 (r3060 m) (Seeds.swap_first h159) (Seeds.swap_first h26) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h15))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL659 (r126 m) h7 h0 h17 h34 h185)

theorem t8795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h129 : W129 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t8794 ctx m h0 h7 h26 h34 h129 h159 h185)
    (fun h27 => ctx.cL803 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_first h129) (Seeds.swap_last h185))
    (fun h28 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h29 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))

theorem L777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h129 : W129 m) (h159 : W159 m) (h185 : W185 m) : False :=
  t8795 ctx m h0 h7 h34 h129 h159 h185

theorem t8796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h66 : W66 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL917 (r852 m) h15 (Seeds.swap_first h0) h129 h44 (Seeds.swap_last (Seeds.swap_first h66)) h79)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL387 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h129) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL565 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h142 h124 (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h66 : W66 m) (h83 : W83 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL970 (r158 m) h66 h61 (Seeds.swap_first h83) (Seeds.swap_first h27) (Seeds.swap_last h129))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL505 (r3918 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h16)) h124 (Seeds.swap_last (Seeds.swap_first h65)))

theorem t8798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h83 : W83 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit6 (r2652 m) h35 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => t8797 ctx m h0 h7 h16 h27 h66 h83 h124 h129 h142)
    (fun h28 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h29 => ctx.cL20 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h29))

theorem t8799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL968 (r170 m) (Seeds.swap_last h7) h79 h16 (Seeds.swap_last h66) (Seeds.swap_first h35) h124)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL508 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h66) h7 h0)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t8798 ctx m h0 h7 h16 h35 h44 h66 h83 h124 h129 h142)

theorem t8800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t8796 ctx m h0 h7 h15 h44 h66 h124 h129 h142)
    (fun h16 => t8799 ctx m h0 h7 h16 h35 h44 h66 h124 h129 h142)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t8801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h124 : W124 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL961 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => t8800 ctx m h0 h7 h35 h44 h66 h124 h129 h142)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t8802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t8801 ctx m h0 h7 h35 h44 h66 h124 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h44 : W44 m) (h66 : W66 m) (h124 : W124 m) : False :=
  t8802 ctx m h0 h7 h35 h44 h66 h124

theorem t8803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.five3 (r3746 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h156) (Seeds.swap_last h180) (Seeds.swap_first h7))
    (fun h157 => ctx.cL11 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_first h157))
    (fun h158 => ctx.cL104 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h159 => ctx.cL121 (r2558 m) h159 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h180) h126 (Seeds.swap_first h42))
    (fun h160 => ctx.cL584 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h160) (Seeds.swap_first h67))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t8804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => t8803 ctx m h0 h7 h16 h26 h35 h42 h67 h121 h126 h143 h180)
    (fun h27 => Seeds.unit98 (r1768 m) (Seeds.swap_first h126) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h67) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h28 => ctx.cL805 m h0 h7 h16 h28 h67 h126)
    (fun h29 => ctx.cL408 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_last h29) (Seeds.swap_first h67))

theorem t8805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h67 : W67 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL587 m h0 h7 h32 h126 h143 h180)
    (fun h33 => ctx.cL568 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h33 h7 (Seeds.swap_last h126) (Seeds.swap_last h67))
    (fun h34 => ctx.cL704 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h7 (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h35 => t8804 ctx m h0 h7 h16 h35 h42 h67 h121 h126 h143 h180)

theorem t8806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h67 : W67 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t8805 ctx m h0 h7 h16 h42 h67 h121 h126 h143 h180)
    (fun h122 => ctx.cL80 (r3032 m) (Seeds.swap_first h122) h143 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h42) h180 (Seeds.swap_first h67))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => ctx.cL225 (r1742 m) h180 (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => ctx.cL329 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h126) (Seeds.swap_last h143))

theorem t8807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL704 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h42))
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h124 => ctx.cL225 (r1742 m) h180 (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => ctx.cL329 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_first h126) (Seeds.swap_last h143))

theorem t8808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h70 : W70 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8807 ctx m h0 h7 h42 h70 h79 h126 h143 h180)
    (fun h80 => Seeds.unit66 (r2215 m) (Seeds.swap_first h126) h42 (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h81 => ctx.cL789 (r3192 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h143) h180 h42 (Seeds.swap_last (Seeds.swap_first h16)) h70)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem t8809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t8806 ctx m h0 h7 h16 h42 h67 h126 h143 h180)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t8808 ctx m h0 h7 h16 h42 h70 h126 h143 h180)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t8810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h67 : W67 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL587 m h0 h7 h32 h126 h143 h180)
    (fun h33 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h34 => ctx.cL704 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h7 (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h35 => ctx.cL43 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t8811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h31 : W31 m) (h42 : W42 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.five3 (r3746 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h156) (Seeds.swap_last h180) (Seeds.swap_first h7))
    (fun h157 => ctx.cL11 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_first h126) (Seeds.swap_first h0) (Seeds.swap_first h157))
    (fun h158 => ctx.cL672 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h159 => ctx.cL20 (r86 m) (Seeds.swap_last h42) h31 (Seeds.swap_first h159))
    (fun h160 => ctx.cL561 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t8812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h71 : W71 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8811 ctx m h0 h7 h17 h31 h42 h126 h143 h180)
    (fun h32 => ctx.cL587 m h0 h7 h32 h126 h143 h180)
    (fun h33 => ctx.cL650 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 h7 (Seeds.swap_first h143) (Seeds.swap_first h71))
    (fun h34 => ctx.cL704 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h7 (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h35 => ctx.cL43 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t8813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t8810 ctx m h0 h7 h17 h42 h67 h126 h143 h180)
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => t8812 ctx m h0 h7 h17 h42 h71 h126 h143 h180)

theorem t8814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t8809 ctx m h0 h7 h16 h42 h126 h143 h180)
    (fun h17 => t8813 ctx m h0 h7 h17 h42 h126 h143 h180)

theorem L860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h126 : W126 m) (h143 : W143 m) (h180 : W180 m) : False :=
  t8814 ctx m h0 h7 h42 h126 h143 h180

theorem t8815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL186 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_last h120) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL595 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_last h120) (Seeds.swap_first h43) h7 (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => ctx.cL460 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h140 h0 (Seeds.swap_first h43))
    (fun h65 => ctx.cL70 (r1022 m) h156 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h43) (Seeds.swap_last h65))

theorem t8816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => ctx.cL394 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h140 (Seeds.swap_first h29) h156)
    (fun h82 => ctx.cL221 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h140) (Seeds.swap_last h43) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h29))
    (fun h83 => Seeds.unit61 (r662 m) h83 (Seeds.swap_last h7) h43 (Seeds.swap_last h140) (Seeds.swap_first h120))

theorem t8817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h43 : W43 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL486 (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL187 (r126 m) h7 h0 h17 h63 (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h140)
    (fun h64 => ctx.cL460 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)) h140 h0 (Seeds.swap_first h43))
    (fun h65 => ctx.cL70 (r1022 m) h156 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h43) (Seeds.swap_last h65))

theorem t8818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8816 ctx m h0 h7 h14 h29 h43 h120 h140 h156)
    (fun h15 => ctx.cL716 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h140 (Seeds.swap_last (Seeds.swap_first h120)) h43)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t8817 ctx m h0 h7 h17 h29 h43 h120 h140 h156)

theorem t8819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => t8815 ctx m h0 h7 h28 h43 h120 h140 h156)
    (fun h29 => t8818 ctx m h0 h7 h29 h43 h120 h140 h156)

theorem L869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h120 : W120 m) (h140 : W140 m) (h156 : W156 m) : False :=
  t8819 ctx m h0 h7 h43 h120 h140 h156

theorem t8820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL1058 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h43) h130 (Seeds.swap_last h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.six5 (r972 m) h65 h121 h43 (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h43 : W43 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => ctx.cL14 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h130 h32)
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => ctx.cL354 (r1632 m) (Seeds.swap_last (Seeds.swap_first h15)) h130 h139 (Seeds.swap_first h0) h64 h34)
    (fun h35 => ctx.cL64 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h7) (Seeds.swap_first h43) h130 (Seeds.swap_last (Seeds.swap_first h35)))

theorem t8822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h43 : W43 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => t8821 ctx m h0 h7 h15 h29 h43 h64 h121 h130 h139 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.six24 m h0 h130 h15 h185 h64 h7)

theorem t8823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL141 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h7) (Seeds.swap_first h43) h130 (Seeds.swap_first h14))
    (fun h15 => t8822 ctx m h0 h7 h15 h29 h43 h64 h121 h130 h139)
    (fun h16 => ctx.cL948 m h0 h7 h16 h29 h43 h64)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL1058 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_first h43) h130 (Seeds.swap_last h63))
    (fun h64 => t8823 ctx m h0 h7 h29 h43 h64 h121 h130 h139)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t8825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => t8820 ctx m h0 h7 h28 h43 h121 h130 h139)
    (fun h29 => t8824 ctx m h0 h7 h29 h43 h121 h130 h139)

theorem L855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h121 : W121 m) (h130 : W130 m) (h139 : W139 m) : False :=
  t8825 ctx m h0 h7 h43 h121 h130 h139

theorem t8826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h43 : W43 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => ctx.cL143 (r3758 m) (Seeds.swap_first h140) (Seeds.swap_last h129) (Seeds.swap_first h32) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h33 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => ctx.cL857 (r914 m) (Seeds.swap_last h15) h140 h129 (Seeds.swap_first h7) h43 h34)
    (fun h35 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t8827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL643 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h7) h122)
    (fun h15 => t8826 ctx m h0 h7 h15 h29 h43 h129 h140)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL906 (r126 m) h7 h0 h17 h122 h140 h160)

theorem t8828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h96 : W96 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r434 m) (Seeds.swap_last h43) h96 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.five3 (r4128 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h160 => t8827 ctx m h0 h7 h29 h43 h122 h129 h140 h160)
    (fun h161 => ctx.cL917 (r2522 m) h29 (Seeds.swap_first h96) (Seeds.swap_last h161) (Seeds.swap_last h0) (Seeds.swap_first h43) (Seeds.swap_last h7))

theorem t8829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch16 m
    (fun h96 => t8828 ctx m h0 h7 h29 h43 h96 h122 h129 h140)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit111 (r2783 m) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)) h98 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit66 (r3 m) h100 h140 h122 h29)
    (fun h101 => ctx.cL704 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t8830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL926 m h0 h7 h27 h43 h129 h140)
    (fun h28 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h29 => t8829 ctx m h0 h7 h29 h43 h122 h129 h140)

theorem L1039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  t8830 ctx m h0 h7 h43 h122 h129 h140

theorem t8831 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h46 : W46 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL150 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h160) (Seeds.swap_first h14) (Seeds.swap_first h130) h7 (Seeds.swap_last h120))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL58 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL186 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h130) (Seeds.swap_last h120))

theorem t8832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL216 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h46 (Seeds.swap_last (Seeds.swap_first h120)) h130)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL408 (r26 m) (Seeds.swap_last h0) h31 h46 h81 h130)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t8831 ctx m h7 h14 h46 h83 h98 h120 h130 h160)

theorem t8833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h46 : W46 m) (h71 : W71 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL138 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h160) (Seeds.swap_last h15) (Seeds.swap_last h120) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL365 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL186 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h130) (Seeds.swap_last h120))

theorem t8834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h46 : W46 m) (h71 : W71 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL534 (r566 m) (Seeds.swap_last h98) (Seeds.swap_last h79) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_first h15) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL408 (r26 m) (Seeds.swap_last h0) h31 h46 h81 h130)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t8833 ctx m h0 h7 h15 h46 h71 h83 h98 h120 h130 h160)

theorem t8835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL49 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_last h66) (Seeds.swap_first h46) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h67 => ctx.cL957 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h120))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit52 (r852 m) h15 (Seeds.swap_first h0) h31 h69)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t8834 ctx m h0 h7 h15 h31 h46 h71 h98 h120 h130 h160)

theorem t8836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8832 ctx m h0 h7 h14 h31 h46 h98 h120 h130 h160)
    (fun h15 => t8835 ctx m h0 h7 h15 h31 h46 h98 h120 h130 h160)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.five40 (r1008 m) h120 h160 h127 h7 h98)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t8836 ctx m h0 h7 h31 h46 h98 h120 h130 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t8838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h46 : W46 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1024 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) (Seeds.swap_first h7) (Seeds.swap_last h33) (Seeds.swap_last h83) h180)
    (fun h181 => Seeds.unit66 (r157 m) (Seeds.swap_first h46) (Seeds.swap_first h120) h181 (Seeds.swap_first h83))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL778 (r2606 m) (Seeds.swap_last h183) (Seeds.swap_last h160) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L768 ctx, L879 ctx, L936 ctx, L1010 ctx, L830 ctx, L797 ctx, L786 ctx, L802 ctx, L720 ctx, L777 ctx, L974 ctx, L860 ctx, L869 ctx, L855 ctx, L1039 ctx, t8837 ctx, t8838 ctx⟩

end SevenDirections.Checked.B112
