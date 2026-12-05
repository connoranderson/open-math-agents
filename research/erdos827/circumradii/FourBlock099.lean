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
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 100. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B99

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL252 : ∀ m : Model G, W0 m → W7 m → W16 m → W100 m → W123 m → False
  cL133 : ∀ m : Model G, W0 m → W7 m → W27 m → W64 m → W159 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL48 : ∀ m : Model G, W0 m → W8 m → W34 m → W71 m → W183 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL264 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W65 m → W120 m → False
  cL279 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W98 m → W125 m → False
  cL275 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W125 m → W143 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL530 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W138 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL673 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W125 m → False
  cL340 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W64 m → W120 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  cL638 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W100 m → W139 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL676 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W181 m → False
  cL685 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W81 m → W121 m → False
  cL532 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W83 m → W125 m → False
  cL665 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W126 m → W161 m → False
  cL475 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W124 m → W126 m → False
  cL519 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W83 m → W126 m → False
  cL328 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → W138 m → False
  cL628 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W63 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL652 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W66 m → W80 m → False
  cL663 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W79 m → W126 m → False
  cL678 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W80 m → W127 m → False
  cL636 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W127 m → False
  cL645 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W67 m → W129 m → False
  cL683 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W80 m → W125 m → False
  cL462 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → W130 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL401 : ∀ m : Model G, W0 m → W7 m → W26 m → W67 m → W125 m → W184 m → False
  cL646 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W184 m → False
  cL641 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W128 m → False
  cL524 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W130 m → False
  cL642 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W131 m → False
  cL679 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W158 m → W182 m → False
  cL589 : ∀ m : Model G, W0 m → W7 m → W27 m → W67 m → W98 m → W181 m → False
  cL664 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → W120 m → False
  cL533 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W142 m → W184 m → False
  cL653 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W158 m → W185 m → False
  cL684 : ∀ m : Model G, W0 m → W7 m → W28 m → W100 m → W128 m → W156 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL620 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W100 m → W120 m → False
  cL666 : ∀ m : Model G, W0 m → W7 m → W29 m → W127 m → W138 m → W161 m → False
  cL600 : ∀ m : Model G, W0 m → W7 m → W32 m → W123 m → W140 m → W185 m → False
  cL599 : ∀ m : Model G, W0 m → W7 m → W32 m → W124 m → W127 m → W183 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL647 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W71 m → W126 m → False
  cL660 : ∀ m : Model G, W0 m → W7 m → W121 m → W130 m → W143 m → W160 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL514 : ∀ m : Model G, W0 m → W7 m → W125 m → W129 m → W139 m → W160 m → False
  cL621 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W101 m → W182 m → False
  cL627 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W71 m → W124 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL658 : ∀ m : Model G, W0 m → W8 m → W29 m → W35 m → W66 m → W124 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  cL644 : ∀ m : Model G, W0 m → W8 m → W34 m → W61 m → W129 m → W181 m → False
  cL674 : ∀ m : Model G, W0 m → W8 m → W61 m → W131 m → W140 m → W185 m → False
  cL670 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W64 m → W82 m → False
  cL649 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W70 m → W120 m → False
  cL662 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W42 m → W97 m → False
  cL634 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W71 m → W96 m → W129 m → False
  cL557 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W71 m → W183 m → False
  cL635 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W96 m → W129 m → False
  cL656 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W98 m → W122 m → False
  cL626 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W69 m → W127 m → False
  cL655 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W69 m → W126 m → W141 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL630 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W67 m → W125 m → False
  cL345 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W64 m → W80 m → W125 m → False
  cL651 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W99 m → W158 m → False
  cL468 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W64 m → W125 m → False
  cL668 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W82 m → W120 m → False
  cL423 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W83 m → W125 m → False
  cL320 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W125 m → W126 m → False
  cL402 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W82 m → W97 m → False
  cL629 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W82 m → W120 m → False
  cL677 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W63 m → W120 m → W142 m → False
  cL657 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → W69 m → W127 m → False
  cL675 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W127 m → W182 m → False
  cL632 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W70 m → W79 m → W127 m → False
  cL631 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W66 m → W79 m → W138 m → False
  cL558 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W80 m → W125 m → W181 m → False
  cL633 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W79 m → W129 m → False
  cL640 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W120 m → W128 m → W143 m → False
  cL661 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W63 m → W70 m → W98 m → False
  cL669 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W100 m → W120 m → W180 m → False
  ct7717 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W42 m → W64 m → W79 m → W86 m → W125 m → W140 m → False
  ct7731 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W64 m → W71 m → W79 m → W86 m → W99 m → W125 m → W140 m → W182 m → False
  ct7738 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W32 m → W42 m → W64 m → W125 m → W161 m → W182 m → False
  ct7747 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W32 m → W45 m → W64 m → W125 m → W161 m → W182 m → False
  ct7758 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W32 m → W46 m → W64 m → W100 m → W125 m → W126 m → W161 m → W182 m → False
  ct7776 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W32 m → W46 m → W64 m → W66 m → W100 m → W125 m → W127 m → W182 m → False
  ct7778 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W46 m → W64 m → W69 m → W79 m → W86 m → W100 m → W125 m → W138 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct7854 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W64 m → W125 m → W182 m → False
  ct7857 : ∀ m : Model G, W0 m → W7 m → W17 m → W26 m → W31 m → W42 m → W64 m → W66 m → W79 m → W99 m → W125 m → W141 m → W184 m → False
  ct7859 : ∀ m : Model G, W0 m → W7 m → W17 m → W21 m → W26 m → W31 m → W42 m → W64 m → W66 m → W83 m → W125 m → W127 m → W141 m → False

theorem t7779 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h46 : W46 m) (h69 : W69 m) (h79 : W79 m) (h89 : W89 m) (h100 : W100 m) (h138 : W138 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch33 m
    (fun h198 => ctx.cL617 (r1894 m) h198 (Seeds.swap_last h182) (Seeds.swap_first h79) (Seeds.swap_first h190) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h199 => ctx.cL1 (r2009 m) (Seeds.swap_last h182) h199)
    (fun h200 => ctx.cL619 (r1947 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h138)) h79 (Seeds.swap_last h200) (Seeds.swap_last h89) (Seeds.swap_first h46))
    (fun h201 => ctx.cL621 (r3533 m) (Seeds.swap_last h89) (Seeds.swap_last h201) (Seeds.swap_last (Seeds.swap_first h190)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h100)) h69)
    (fun h202 => ctx.cL1 (r3533 m) (Seeds.swap_last h89) h202)
    (fun h203 => ctx.cL20 (r3929 m) (Seeds.swap_last (Seeds.swap_first h182)) h203 h190)

theorem t7780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h89 : W89 m) (h100 : W100 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch31 m
    (fun h186 => ctx.cL345 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h186) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h89) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h187 => ctx.cL1 (r1853 m) (Seeds.swap_last h64) h187)
    (fun h188 => ctx.cL620 (r1981 m) h182 (Seeds.swap_last h69) (Seeds.swap_first h79) h188 (Seeds.swap_last h89) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h189 => ctx.cL1 (r2579 m) (Seeds.swap_last h125) h189)
    (fun h190 => t7779 ctx m h17 h46 h69 h79 h89 h100 h138 h182 h190)
    (fun h191 => ctx.cL1 (r3531 m) (Seeds.swap_last h89) h191)

theorem t7781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h125 : W125 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => ctx.ct7778 m h0 h7 h17 h26 h46 h64 h69 h79 h86 h100 h125 h138 h182)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => t7780 ctx m h0 h7 h17 h26 h46 h64 h69 h79 h89 h100 h125 h138 h182)

theorem t7782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h125 : W125 m) (h127 : W127 m) (h132 : W132 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL276 (r1 m) h0 h7 h20 h26 h64 h125)
    (fun h21 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h22 => ctx.cL320 (r1 m) h0 h7 h22 h26 h64 h125 h132)
    (fun h23 => ctx.cL622 (r886 m) h132 h127 (Seeds.swap_first h0) (Seeds.swap_last h23) (Seeds.swap_last h17) (Seeds.swap_first h32))

theorem t7783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) (h186 : W186 m) : False :=
  branch22 m
    (fun h132 => t7782 ctx m h0 h7 h17 h26 h32 h64 h125 h127 h132)
    (fun h133 => ctx.cL1 (r1001 m) h127 h133)
    (fun h134 => ctx.cL350 (r1 m) h0 h7 h26 h64 h134 h186)
    (fun h135 => ctx.cL1 (r1785 m) (Seeds.swap_last h135) (Seeds.swap_last h186))
    (fun h136 => ctx.cL462 (r1 m) h0 h7 h26 h64 h125 h136)
    (fun h137 => ctx.cL623 (r2511 m) (Seeds.swap_last (Seeds.swap_first h186)) (Seeds.swap_last h137) h182 (Seeds.swap_first h127) (Seeds.swap_last h161) (Seeds.swap_first h138))

theorem t7784 (ctx : Inputs G) (m : Model G) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) (h188 : W188 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1757 m) (Seeds.swap_last h69) h192)
    (fun h193 => ctx.cL1 (r1985 m) h182 h193)
    (fun h194 => ctx.cL1 (r2105 m) h188 h194)
    (fun h195 => ctx.cL624 (r927 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h125) (Seeds.swap_first h161) (Seeds.swap_first h195) (Seeds.swap_last h188))
    (fun h196 => ctx.cL625 (r4625 m) (Seeds.swap_first h188) (Seeds.swap_first h196) h182 (Seeds.swap_last h125) (Seeds.swap_first h127) (Seeds.swap_last h161))
    (fun h197 => ctx.cL0 (r3905 m) (Seeds.swap_first h182) h197 h188)

theorem t7785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch12 m
    (fun h72 => ctx.cL626 (r1697 m) h69 (Seeds.swap_first h72) (Seeds.swap_last h64) h182 h190 h80 h100)
    (fun h73 => ctx.cL401 (r1 m) h0 h7 h26 h73 h125 h190)
    (fun h74 => ctx.cL627 (r1851 m) (Seeds.swap_last h64) (Seeds.swap_last h182) h190 h80 h74 (Seeds.swap_last h100))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL628 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h64) (Seeds.swap_last h76) h190 (Seeds.swap_first h80))
    (fun h77 => ctx.cL1 (r2811 m) (Seeds.swap_last h77) h190)

theorem t7786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch31 m
    (fun h186 => t7783 ctx m h0 h7 h17 h26 h32 h64 h125 h127 h138 h161 h182 h186)
    (fun h187 => ctx.cL1 (r1853 m) (Seeds.swap_last h64) h187)
    (fun h188 => t7784 ctx m h69 h125 h127 h138 h161 h182 h188)
    (fun h189 => ctx.cL1 (r2579 m) (Seeds.swap_last h125) h189)
    (fun h190 => t7785 ctx m h0 h7 h26 h64 h69 h80 h100 h125 h182 h190)
    (fun h191 => ctx.cL276 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h191) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) (h135 : W135 m) : False :=
  branch12 m
    (fun h72 => ctx.cL629 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h135 h127 h32 (Seeds.swap_last (Seeds.swap_first h72)))
    (fun h73 => ctx.cL630 (r1 m) h0 h7 h21 h26 h64 h73 h125)
    (fun h74 => ctx.cL624 (r3607 m) (Seeds.swap_first h32) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h127) h21 (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL497 (r3607 m) (Seeds.swap_first h32) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h127) h21 h76)
    (fun h77 => ctx.cL631 (r2320 m) (Seeds.swap_first h127) (Seeds.swap_first h135) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h77) (Seeds.swap_last h21))

theorem t7788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h69 : W69 m) (h125 : W125 m) (h127 : W127 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h133 => ctx.cL1 (r1001 m) h127 h133)
    (fun h134 => ctx.cL623 (r937 m) (Seeds.swap_last h21) h134 (Seeds.swap_last h17) h127 h32 h69)
    (fun h135 => t7787 ctx m h0 h7 h17 h21 h26 h32 h64 h69 h125 h127 h135)
    (fun h136 => ctx.cL462 (r1 m) h0 h7 h26 h64 h125 h136)
    (fun h137 => ctx.cL350 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h137) (Seeds.swap_first h21))

theorem t7789 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h22 : W22 m) (h32 : W32 m) (h46 : W46 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch9 m
    (fun h54 => ctx.cL632 (r1216 m) h46 (Seeds.swap_first h54) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h138) h7 h22 (Seeds.swap_first h83))
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL514 (r4339 m) (Seeds.swap_first h56) (Seeds.swap_first h22) (Seeds.swap_first h17) h46 h7 (Seeds.swap_first h83))
    (fun h57 => ctx.cL1 (r1217 m) h46 h57)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL20 (r4445 m) (Seeds.swap_first h22) (Seeds.swap_last (Seeds.swap_first h59)) (Seeds.swap_last h17))

theorem t7790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h23 : W23 m) (h32 : W32 m) (h69 : W69 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r929 m) (Seeds.swap_last h138) h150)
    (fun h151 => ctx.cL624 (r2473 m) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h127) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h151) h23)
    (fun h152 => ctx.cL625 (r4588 m) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_first h152) (Seeds.swap_last h17) (Seeds.swap_first h0) h127 h32)
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1 (r2069 m) (Seeds.swap_last h23) h154)
    (fun h155 => ctx.cL0 (r3869 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h155) (Seeds.swap_last h23))

theorem t7791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h69 : W69 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL276 (r1 m) h0 h7 h20 h26 h64 h125)
    (fun h21 => t7788 ctx m h0 h7 h17 h21 h26 h32 h64 h69 h125 h127)
    (fun h22 => t7789 ctx m h7 h17 h22 h32 h46 h83 h138)
    (fun h23 => t7790 ctx m h0 h17 h23 h32 h69 h127 h138)

theorem t7792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t7781 ctx m h0 h7 h17 h26 h46 h64 h69 h79 h100 h125 h138 h182)
    (fun h80 => t7786 ctx m h0 h7 h17 h26 h32 h64 h69 h80 h100 h125 h127 h138 h161 h182)
    (fun h81 => ctx.cL1 (r1809 m) h64 h81)
    (fun h82 => ctx.cL20 (r1809 m) h64 (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h83 => t7791 ctx m h0 h7 h17 h26 h32 h46 h64 h69 h83 h125 h127 h138)

theorem t7793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h69 : W69 m) (h100 : W100 m) (h125 : W125 m) (h127 : W127 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => t7792 ctx m h0 h7 h17 h26 h32 h46 h64 h69 h100 h125 h127 h138 h161 h182)
    (fun h139 => ctx.cL0 (r2319 m) (Seeds.swap_first h127) h125 h139)
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL252 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h26))
    (fun h142 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h143 => ctx.cL20 (r2319 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))

theorem t7794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h127 : W127 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.ct7776 m h0 h7 h17 h26 h32 h46 h64 h66 h100 h125 h127 h182)
    (fun h67 => ctx.cL0 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h127))
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => t7793 ctx m h0 h7 h17 h26 h32 h46 h64 h69 h100 h125 h127 h161 h182)
    (fun h70 => ctx.cL20 (r3975 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => ctx.cL1 (r2649 m) h71 h100)

theorem t7795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h54 : W54 m) (h64 : W64 m) (h80 : W80 m) (h85 : W85 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r101 m) (Seeds.swap_last h18) (Seeds.swap_last h54))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL276 (r1 m) h0 h7 h20 h26 h64 h125)
    (fun h21 => ctx.cL634 (r173 m) (Seeds.swap_last h7) h85 h80 (Seeds.swap_first h21) h46 (Seeds.swap_last h54) (Seeds.swap_first h139))
    (fun h22 => ctx.cL635 (r173 m) (Seeds.swap_last h7) h85 h80 h22 h17 (Seeds.swap_last h54) (Seeds.swap_first h139))
    (fun h23 => ctx.cL519 (r1216 m) h46 (Seeds.swap_first h54) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t7796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h80 : W80 m) (h85 : W85 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch9 m
    (fun h54 => t7795 ctx m h0 h7 h17 h26 h46 h54 h64 h80 h85 h125 h139)
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL636 (r3637 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h46) (Seeds.swap_last h56) (Seeds.swap_last (Seeds.swap_first h139)) h85)
    (fun h57 => ctx.cL1 (r1217 m) h46 h57)
    (fun h58 => ctx.cL637 (r3637 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h46) (Seeds.swap_last h58) h85)
    (fun h59 => ctx.cL638 (r403 m) h85 (Seeds.swap_last h7) (Seeds.swap_last h80) h46 (Seeds.swap_first h59) (Seeds.swap_first h139))

theorem t7797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h80 : W80 m) (h86 : W86 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r627 m) (Seeds.swap_last h20) h86)
    (fun h21 => ctx.cL639 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h17 h86 h80 h139)
    (fun h22 => ctx.cL640 (r3637 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h7) h86 h22)
    (fun h23 => ctx.cL506 (r3843 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last h139) h23 h86)

theorem t7798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h139 : W139 m) (h186 : W186 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t7796 ctx m h0 h7 h17 h26 h32 h46 h64 h80 h85 h125 h139)
    (fun h86 => t7797 ctx m h0 h7 h17 h46 h80 h86 h139)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => ctx.cL345 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h186) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h89) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7799 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) (h188 : W188 m) : False :=
  branch25 m
    (fun h150 => ctx.cL209 (r1761 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h125) h188 h139 (Seeds.swap_first h150))
    (fun h151 => ctx.cL530 (r3399 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h188) (Seeds.swap_first h151))
    (fun h152 => ctx.cL641 (r3081 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h125) (Seeds.swap_last h188) h129 (Seeds.swap_last h152))
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL642 (r3081 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h125) (Seeds.swap_last h188) h129 h154)
    (fun h155 => ctx.cL524 (r3081 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_first h125) (Seeds.swap_last h188) h129 h155)

theorem t7800 (ctx : Inputs G) (m : Model G) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h107 : W107 m) (h129 : W129 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch32 m
    (fun h192 => ctx.cL1 (r1763 m) (Seeds.swap_last h129) h192)
    (fun h193 => ctx.cL1 (r1985 m) h182 h193)
    (fun h194 => ctx.cL18 (r3173 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h107) h194)
    (fun h195 => ctx.cL599 (r3904 m) (Seeds.swap_first h182) (Seeds.swap_first h195) (Seeds.swap_first h80) h190 (Seeds.swap_last h64) (Seeds.swap_last h107))
    (fun h196 => ctx.cL1 (r2825 m) h190 h196)
    (fun h197 => ctx.cL600 (r4765 m) (Seeds.swap_last (Seeds.swap_first h190)) (Seeds.swap_last (Seeds.swap_first h107)) (Seeds.swap_last (Seeds.swap_first h197)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h100) (Seeds.swap_last h80))

theorem t7801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch17 m
    (fun h102 => ctx.cL601 (r2231 m) (Seeds.swap_first h102) h100 (Seeds.swap_last (Seeds.swap_first h64)) h66 (Seeds.swap_last h190) (Seeds.swap_first h182))
    (fun h103 => ctx.cL643 (r1851 m) (Seeds.swap_last h64) (Seeds.swap_last h182) h190 h80 (Seeds.swap_last h100) (Seeds.swap_first h103))
    (fun h104 => ctx.cL468 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h190) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h104) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h105 => ctx.cL25 (r201 m) (Seeds.swap_last h66) h80 h64 (Seeds.swap_first h100) h105)
    (fun h106 => ctx.cL1 (r2835 m) (Seeds.swap_last h106) (Seeds.swap_last h190))
    (fun h107 => t7800 ctx m h64 h80 h100 h107 h129 h182 h190)

theorem t7802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch31 m
    (fun h186 => t7798 ctx m h0 h7 h17 h26 h32 h46 h64 h80 h125 h139 h186)
    (fun h187 => ctx.cL1 (r1853 m) (Seeds.swap_last h64) h187)
    (fun h188 => t7799 ctx m h17 h125 h129 h139 h161 h182 h188)
    (fun h189 => ctx.cL1 (r2579 m) (Seeds.swap_last h125) h189)
    (fun h190 => t7801 ctx m h0 h7 h26 h64 h66 h80 h100 h125 h129 h182 h190)
    (fun h191 => ctx.cL276 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h191) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL280 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_last h66) (Seeds.swap_last h138))
    (fun h139 => t7802 ctx m h0 h7 h17 h26 h32 h46 h64 h66 h80 h100 h125 h129 h139 h161 h182)
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL0 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) h141)
    (fun h142 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h143 => ctx.cL20 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t7804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h66 : W66 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL633 m h0 h7 h26 h32 h46 h79 h129)
    (fun h80 => t7803 ctx m h0 h7 h17 h26 h32 h46 h64 h66 h80 h100 h125 h129 h161 h182)
    (fun h81 => ctx.cL1 (r1809 m) h64 h81)
    (fun h82 => ctx.cL20 (r1809 m) h64 (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h83 => ctx.cL644 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) (Seeds.swap_first h46) h0 h26)

theorem t7805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t7804 ctx m h0 h7 h17 h26 h32 h46 h64 h66 h100 h125 h129 h161 h182)
    (fun h67 => ctx.cL645 m h0 h7 h26 h46 h67 h129)
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => ctx.cL1 (r1753 m) (Seeds.swap_last h69) (Seeds.swap_last h129))
    (fun h70 => ctx.cL20 (r3975 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => ctx.cL1 (r2649 m) h71 h100)

theorem t7806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h100 : W100 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.ct7758 m h0 h7 h17 h26 h32 h46 h64 h100 h125 h126 h161 h182)
    (fun h127 => t7794 ctx m h0 h7 h17 h26 h32 h46 h64 h100 h125 h127 h161 h182)
    (fun h128 => ctx.cL0 (r27 m) (Seeds.swap_last h0) h32 (Seeds.swap_last h128))
    (fun h129 => t7805 ctx m h0 h7 h17 h26 h32 h46 h64 h100 h125 h129 h161 h182)
    (fun h130 => ctx.cL20 (r3273 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130))
    (fun h131 => ctx.cL0 (r3273 m) (Seeds.swap_first h125) (Seeds.swap_last h161) h131)

theorem t7807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h64 : W64 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL589 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_first h46) (Seeds.swap_last h0) h7 h125)
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL20 (r1851 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_last h98))
    (fun h99 => ctx.cL542 m h0 h7 h26 h32 h46 h99)
    (fun h100 => t7806 ctx m h0 h7 h17 h26 h32 h46 h64 h100 h125 h161 h182)
    (fun h101 => ctx.cL0 (r1851 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_last h101))

theorem t7808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.ct7738 m h0 h7 h17 h26 h32 h42 h64 h125 h161 h182)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => ctx.ct7747 m h0 h7 h17 h26 h32 h45 h64 h125 h161 h182)
    (fun h46 => t7807 ctx m h0 h7 h17 h26 h32 h46 h64 h125 h161 h182)
    (fun h47 => ctx.cL0 (r2889 m) (Seeds.swap_first h26) h47 h32)

theorem t7809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL558 (r126 m) h7 h0 h17 h26 h32 (Seeds.swap_last (Seeds.swap_first h125)) h156)
    (fun h157 => ctx.cL20 (r3061 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3781 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL1 (r2553 m) h125 h159)
    (fun h160 => ctx.cL20 (r3997 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t7808 ctx m h0 h7 h17 h26 h32 h64 h125 h161 h182)

theorem t7810 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h89 : W89 m) (h99 : W99 m) (h140 : W140 m) (h182 : W182 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL647 (r203 m) (Seeds.swap_last h66) h91 h64 (Seeds.swap_first h89) h99 h182)
    (fun h92 => ctx.cL0 (r2921 m) (Seeds.swap_first h79) h89 h92)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL597 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h94) (Seeds.swap_last h89))
    (fun h95 => ctx.cL20 (r2921 m) (Seeds.swap_first h79) h89 h95)

theorem t7811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h140 : W140 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => ctx.ct7717 m h0 h7 h17 h26 h42 h64 h79 h86 h125 h140)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => t7810 ctx m h17 h42 h64 h66 h79 h89 h99 h140 h182)

theorem t7812 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h86 : W86 m) (h99 : W99 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL648 (r2919 m) (Seeds.swap_first h79) (Seeds.swap_first h64) (Seeds.swap_last h86) (Seeds.swap_first h99) (Seeds.swap_last h182) h91)
    (fun h92 => ctx.cL1 (r641 m) h86 h92)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL649 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h86) h42 h17 h94 (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h95 => ctx.cL650 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) (Seeds.swap_last h141) (Seeds.swap_last h42) h86)

theorem t7813 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h89 : W89 m) (h99 : W99 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch33 m
    (fun h198 => ctx.cL1 (r1883 m) (Seeds.swap_last h141) h198)
    (fun h199 => ctx.cL1 (r2009 m) (Seeds.swap_last h182) h199)
    (fun h200 => ctx.cL649 (r2919 m) (Seeds.swap_first h79) (Seeds.swap_first h64) h89 (Seeds.swap_first h99) (Seeds.swap_last h182) h200 (Seeds.swap_last h66))
    (fun h201 => ctx.cL648 (r397 m) h79 (Seeds.swap_last h7) h89 h42 h17 h201)
    (fun h202 => ctx.cL1 (r3533 m) (Seeds.swap_last h89) h202)
    (fun h203 => ctx.cL650 (r3928 m) (Seeds.swap_last (Seeds.swap_first h182)) h203 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h89))

theorem t7814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => t7812 ctx m h7 h17 h42 h64 h66 h79 h86 h99 h141 h182)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => t7813 ctx m h7 h17 h42 h64 h66 h79 h89 h99 h141 h182)

theorem t7815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h127 : W127 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL0 (r61 m) h42 h7 h138)
    (fun h139 => ctx.cL0 (r2319 m) (Seeds.swap_first h127) h125 h139)
    (fun h140 => t7811 ctx m h0 h7 h17 h26 h42 h64 h66 h79 h99 h125 h140 h182)
    (fun h141 => t7814 ctx m h0 h7 h17 h26 h42 h64 h66 h79 h99 h125 h141 h182)
    (fun h142 => ctx.cL20 (r2553 m) h125 (Seeds.swap_last h160) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r2319 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))

theorem t7816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL0 (r157 m) h66 h0 (Seeds.swap_first h126))
    (fun h127 => t7815 ctx m h0 h7 h17 h26 h42 h64 h66 h79 h99 h125 h127 h160 h182)
    (fun h128 => ctx.cL1 (r1249 m) (Seeds.swap_last h34) (Seeds.swap_last h128))
    (fun h129 => ctx.cL651 (r170 m) (Seeds.swap_last h7) h79 h64 h17 h26 h34 h129)
    (fun h130 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t7817 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h86 : W86 m) (h107 : W107 m) (h140 : W140 m) (h182 : W182 m) (h186 : W186 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1 (r203 m) (Seeds.swap_last h66) h90)
    (fun h91 => ctx.cL655 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_first h91) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h140) (Seeds.swap_last h42) (Seeds.swap_first h7) h86)
    (fun h92 => ctx.cL1 (r641 m) h86 h92)
    (fun h93 => ctx.cL656 (r1853 m) (Seeds.swap_last h64) h186 (Seeds.swap_last h182) h86 (Seeds.swap_last h83) h93 (Seeds.swap_last h107))
    (fun h94 => ctx.cL18 (r3131 m) (Seeds.swap_first h64) h107 h94)
    (fun h95 => ctx.cL20 (r4361 m) (Seeds.swap_first h86) (Seeds.swap_first h95) h83)

theorem t7818 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h107 : W107 m) (h140 : W140 m) (h182 : W182 m) (h186 : W186 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL70 (r2927 m) (Seeds.swap_first h85) h83 (Seeds.swap_first h99) h186 (Seeds.swap_last h66))
    (fun h86 => t7817 ctx m h7 h17 h42 h64 h66 h83 h86 h107 h140 h182 h186)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL0 (r1811 m) h64 (Seeds.swap_last h88) h107)
    (fun h89 => ctx.cL1 (r3489 m) h89 h107)

theorem t7819 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h140 : W140 m) (h182 : W182 m) (h186 : W186 m) : False :=
  branch17 m
    (fun h102 => ctx.cL18 (r2228 m) (Seeds.swap_first h102) (Seeds.swap_first h186) (Seeds.swap_last h7))
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL654 (r1747 m) h186 (Seeds.swap_last h64) h182 (Seeds.swap_first h66) (Seeds.swap_first h104) h99)
    (fun h105 => ctx.cL1 (r2537 m) h99 h105)
    (fun h106 => ctx.cL391 (r1853 m) (Seeds.swap_last h64) h186 (Seeds.swap_last h182) (Seeds.swap_last h83) (Seeds.swap_first h66) (Seeds.swap_last h106))
    (fun h107 => t7818 ctx m h7 h17 h42 h64 h66 h83 h99 h107 h140 h182 h186)

theorem t7820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h66 : W66 m) (h125 : W125 m) (h129 : W129 m) (h137 : W137 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL20 (r5 m) h0 h20 h137)
    (fun h21 => ctx.cL350 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h137) (Seeds.swap_first h21))
    (fun h22 => ctx.cL650 (r2440 m) (Seeds.swap_first h129) (Seeds.swap_last h137) (Seeds.swap_first h66) (Seeds.swap_last h34) (Seeds.swap_last h22))
    (fun h23 => ctx.cL275 (r127 m) h7 h0 h23 h64 h26 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h137))

theorem t7821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h66 : W66 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h182 : W182 m) (h188 : W188 m) : False :=
  branch22 m
    (fun h132 => ctx.cL657 (r1721 m) h129 (Seeds.swap_first h132) (Seeds.swap_last h125) h182 h188 h140 h160)
    (fun h133 => ctx.cL658 (r2553 m) h125 (Seeds.swap_last h160) h182 h188 (Seeds.swap_first h133) (Seeds.swap_last h140))
    (fun h134 => ctx.cL275 (r3169 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h188) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)) h0 h134)
    (fun h135 => ctx.cL1 (r1721 m) h129 h135)
    (fun h136 => ctx.cL1 (r2097 m) (Seeds.swap_last h136) h188)
    (fun h137 => t7820 ctx m h0 h7 h26 h34 h64 h66 h125 h129 h137)

theorem t7822 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h148 : W148 m) (h160 : W160 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch25 m
    (fun h150 => ctx.cL659 (r935 m) h150 h140 h129 (Seeds.swap_first h160) (Seeds.swap_first h190))
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL660 (r4487 m) (Seeds.swap_first h152) (Seeds.swap_first h148) h140 h129 (Seeds.swap_first h125) (Seeds.swap_first h160))
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL1 (r2081 m) h148 h154)
    (fun h155 => ctx.cL661 (r1761 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h125) h190 (Seeds.swap_first h140) (Seeds.swap_last h155) h148)

theorem t7823 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h50 : W50 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch24 m
    (fun h144 => ctx.cL20 (r1627 m) (Seeds.swap_first h144) (Seeds.swap_first h7) (Seeds.swap_first h50))
    (fun h145 => ctx.cL25 (r1761 m) (Seeds.swap_last h129) h182 (Seeds.swap_last h125) (Seeds.swap_first h140) h145)
    (fun h146 => ctx.cL20 (r2579 m) (Seeds.swap_last h125) (Seeds.swap_last h190) (Seeds.swap_last h146))
    (fun h147 => ctx.cL20 (r1843 m) h147 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h50)))
    (fun h148 => t7822 ctx m h17 h125 h129 h140 h148 h160 h182 h190)
    (fun h149 => ctx.cL0 (r2579 m) (Seeds.swap_last h125) (Seeds.swap_last h190) (Seeds.swap_last h149))

theorem t7824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h182 : W182 m) (h190 : W190 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => t7823 ctx m h7 h17 h50 h125 h129 h140 h160 h182 h190)
    (fun h51 => ctx.cL278 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h190) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h51) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h52 => ctx.cL302 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h190) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h52) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h53 => ctx.cL279 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h190) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h53) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch31 m
    (fun h186 => t7819 ctx m h7 h17 h26 h42 h64 h66 h83 h99 h140 h182 h186)
    (fun h187 => ctx.cL1 (r1853 m) (Seeds.swap_last h64) h187)
    (fun h188 => t7821 ctx m h0 h7 h26 h34 h64 h66 h125 h129 h140 h160 h182 h188)
    (fun h189 => ctx.cL1 (r2579 m) (Seeds.swap_last h125) h189)
    (fun h190 => t7824 ctx m h0 h7 h17 h26 h42 h64 h125 h129 h140 h160 h182 h190)
    (fun h191 => ctx.cL276 (r3295 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h191) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t7826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h129 : W129 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL0 (r61 m) h42 h7 h138)
    (fun h139 => ctx.cL448 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 (Seeds.swap_last h17) h139)
    (fun h140 => t7825 ctx m h0 h7 h17 h26 h34 h42 h64 h66 h83 h99 h125 h129 h140 h160 h182)
    (fun h141 => ctx.cL0 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) h141)
    (fun h142 => ctx.cL20 (r2553 m) h125 (Seeds.swap_last h160) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t7827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL0 (r157 m) h66 h0 (Seeds.swap_first h126))
    (fun h127 => ctx.cL653 (r1248 m) (Seeds.swap_last h34) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h17)) h26 (Seeds.swap_first h83) (Seeds.swap_last h64))
    (fun h128 => ctx.cL1 (r1249 m) (Seeds.swap_last h34) (Seeds.swap_last h128))
    (fun h129 => t7826 ctx m h0 h7 h17 h26 h34 h42 h64 h66 h83 h99 h125 h129 h160 h182)
    (fun h130 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t7828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => t7816 ctx m h0 h7 h17 h26 h34 h42 h64 h66 h79 h99 h125 h160 h182)
    (fun h80 => ctx.cL652 m h0 h7 h26 h34 h66 h80)
    (fun h81 => ctx.cL1 (r1809 m) h64 h81)
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => t7827 ctx m h0 h7 h17 h26 h34 h42 h64 h66 h83 h99 h125 h160 h182)

theorem t7829 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h21 : W21 m) (h34 : W34 m) (h42 : W42 m) (h71 : W71 m) (h79 : W79 m) (h89 : W89 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r941 m) (Seeds.swap_last h21) (Seeds.swap_last h150))
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => ctx.cL664 (r1249 m) (Seeds.swap_last h34) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h152) h21 (Seeds.swap_first h71))
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL665 (r3867 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last h154) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h21) (Seeds.swap_last h89))
    (fun h155 => ctx.cL48 (r2920 m) (Seeds.swap_first h79) h89 h42 (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h155))

theorem t7830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h89 : W89 m) (h125 : W125 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL276 (r1 m) h0 h7 h20 h26 h64 h125)
    (fun h21 => t7829 ctx m h17 h21 h34 h42 h71 h79 h89 h127 h140)
    (fun h22 => ctx.cL532 (r397 m) h79 (Seeds.swap_last h7) h89 h17 h22 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h23 => ctx.cL533 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h23) (Seeds.swap_last h89))

theorem t7831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h127 : W127 m) (h140 : W140 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => ctx.ct7731 m h0 h7 h17 h26 h64 h71 h79 h86 h99 h125 h140 h182)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => t7830 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h79 h89 h125 h127 h140)

theorem t7832 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h71 : W71 m) (h79 : W79 m) (h86 : W86 m) (h99 : W99 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch33 m
    (fun h198 => ctx.cL1 (r1883 m) (Seeds.swap_last h141) h198)
    (fun h199 => ctx.cL1 (r2009 m) (Seeds.swap_last h182) h199)
    (fun h200 => ctx.cL597 (r4011 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h182) (Seeds.swap_last h99) (Seeds.swap_last h200) h86)
    (fun h201 => ctx.cL647 (r3202 m) (Seeds.swap_last (Seeds.swap_first h141)) h201 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_first h42) (Seeds.swap_last h17))
    (fun h202 => ctx.cL0 (r401 m) h79 (Seeds.swap_last h86) h202)
    (fun h203 => ctx.cL20 (r401 m) h79 (Seeds.swap_last h86) (Seeds.swap_last h203))

theorem t7833 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h21 : W21 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h89 : W89 m) (h141 : W141 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL666 (r4393 m) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_first h89) (Seeds.swap_last h21) h42 h79 h17)
    (fun h51 => ctx.cL20 (r3487 m) h89 (Seeds.swap_last (Seeds.swap_first h51)) (Seeds.swap_last (Seeds.swap_first h21)))
    (fun h52 => ctx.cL667 (r1947 m) (Seeds.swap_last h17) (Seeds.swap_last h141) h79 (Seeds.swap_first h21) (Seeds.swap_last (Seeds.swap_first h42)) h52)
    (fun h53 => ctx.cL1 (r3481 m) h53 h89)

theorem t7834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h89 : W89 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL276 (r1 m) h0 h7 h20 h26 h64 h125)
    (fun h21 => t7833 ctx m h17 h21 h26 h42 h79 h89 h141)
    (fun h22 => ctx.cL423 (r1 m) h0 h7 h22 h26 h64 h89 h125)
    (fun h23 => ctx.cL668 (r397 m) h79 (Seeds.swap_last h7) h89 h42 h17 h23 (Seeds.swap_last (Seeds.swap_first h141)))

theorem t7835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => t7832 ctx m h7 h17 h42 h71 h79 h86 h99 h141 h182)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => t7834 ctx m h0 h7 h17 h26 h42 h64 h79 h89 h125 h141)

theorem t7836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h127 : W127 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL0 (r61 m) h42 h7 h138)
    (fun h139 => ctx.cL0 (r2319 m) (Seeds.swap_first h127) h125 h139)
    (fun h140 => t7831 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h79 h99 h125 h127 h140 h182)
    (fun h141 => t7835 ctx m h0 h7 h17 h26 h42 h64 h71 h79 h99 h125 h141 h182)
    (fun h142 => ctx.cL20 (r2553 m) h125 (Seeds.swap_last h160) (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r2319 m) (Seeds.swap_first h127) h125 (Seeds.swap_first h143))

theorem t7837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL663 m h0 h7 h26 h34 h79 h126)
    (fun h127 => t7836 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h79 h99 h125 h127 h160 h182)
    (fun h128 => ctx.cL1 (r1249 m) (Seeds.swap_last h34) (Seeds.swap_last h128))
    (fun h129 => ctx.cL669 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h64) (Seeds.swap_last h26) (Seeds.swap_first h17) (Seeds.swap_first h7))
    (fun h130 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t7838 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h50 : W50 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h89 : W89 m) (h99 : W99 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch33 m
    (fun h198 => ctx.cL1 (r1883 m) (Seeds.swap_last h141) h198)
    (fun h199 => ctx.cL1 (r2009 m) (Seeds.swap_last h182) h199)
    (fun h200 => ctx.cL18 (r173 m) (Seeds.swap_last h7) (Seeds.swap_last h50) h200)
    (fun h201 => ctx.cL655 (r3928 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h201) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h64) (Seeds.swap_last h89))
    (fun h202 => ctx.cL1 (r3533 m) (Seeds.swap_last h89) h202)
    (fun h203 => ctx.cL20 (r4853 m) (Seeds.swap_last (Seeds.swap_first h89)) (Seeds.swap_last (Seeds.swap_first h203)) (Seeds.swap_last h80))

theorem t7839 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h42 : W42 m) (h50 : W50 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL670 (r403 m) h85 (Seeds.swap_last h7) (Seeds.swap_last h80) (Seeds.swap_last h50) h42 (Seeds.swap_first h21) h17)
    (fun h86 => ctx.cL1 (r673 m) (Seeds.swap_last h50) (Seeds.swap_last h86))
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL0 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h88 (Seeds.swap_last h50))
    (fun h89 => t7838 ctx m h7 h50 h64 h71 h80 h89 h99 h141 h182)

theorem t7840 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => t7839 ctx m h7 h17 h21 h42 h50 h64 h71 h80 h99 h141 h182)
    (fun h51 => ctx.cL18 (r860 m) h21 h51 h64)
    (fun h52 => ctx.cL671 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h17 h80 h52 h42)
    (fun h53 => ctx.cL654 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h17) h141 (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h42))

theorem t7841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h22 : W22 m) (h26 : W26 m) (h34 : W34 m) (h71 : W71 m) (h76 : W76 m) (h107 : W107 m) (h126 : W126 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL672 (r29 m) (Seeds.swap_last h0) h37 h34 h22 h17 h76)
    (fun h38 => ctx.cL0 (r2933 m) (Seeds.swap_last (Seeds.swap_first h26)) h107 (Seeds.swap_last h38))
    (fun h39 => ctx.cL673 (r749 m) (Seeds.swap_last (Seeds.swap_first h0)) h39 h34 h22 h126 h76)
    (fun h40 => ctx.cL20 (r2933 m) (Seeds.swap_last (Seeds.swap_first h26)) h107 h40)
    (fun h41 => ctx.cL674 (r4441 m) (Seeds.swap_first h22) (Seeds.swap_last (Seeds.swap_first h41)) (Seeds.swap_first h76) (Seeds.swap_last h17) h34 h71)

theorem t7842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h22 : W22 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h71 : W71 m) (h107 : W107 m) (h126 : W126 m) : False :=
  branch12 m
    (fun h72 => ctx.cL20 (r1485 m) (Seeds.swap_first h72) h64 (Seeds.swap_first h107))
    (fun h73 => ctx.cL25 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h0) h73)
    (fun h74 => ctx.cL20 (r4377 m) (Seeds.swap_last (Seeds.swap_first h74)) (Seeds.swap_first h107) h64)
    (fun h75 => ctx.cL20 (r1701 m) h75 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h107)))
    (fun h76 => t7841 ctx m h0 h17 h22 h26 h34 h71 h76 h107 h126)
    (fun h77 => ctx.cL20 (r4689 m) (Seeds.swap_first h77) (Seeds.swap_last (Seeds.swap_first h107)) (Seeds.swap_last h64))

theorem t7843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h22 : W22 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h71 : W71 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch17 m
    (fun h102 => ctx.cL278 (r1 m) h0 h7 h22 h26 h102 h125)
    (fun h103 => ctx.cL1 (r413 m) (Seeds.swap_last h26) h103)
    (fun h104 => ctx.cL279 (r1 m) h0 h7 h22 h26 h64 h104 h125)
    (fun h105 => ctx.cL1 (r2537 m) h99 h105)
    (fun h106 => ctx.cL302 (r1 m) h0 h7 h22 h64 h106 h125)
    (fun h107 => t7842 ctx m h0 h17 h22 h26 h34 h64 h71 h107 h126)

theorem t7844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h23 : W23 m) (h34 : W34 m) (h64 : W64 m) (h71 : W71 m) (h90 : W90 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL675 (r1924 m) h17 (Seeds.swap_first h90) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h126)) h23 (Seeds.swap_first h34) h37)
    (fun h38 => ctx.cL676 (r1924 m) h17 (Seeds.swap_first h90) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h126)) h23 h38)
    (fun h39 => ctx.cL133 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last (Seeds.swap_first h125)) h39)
    (fun h40 => ctx.cL35 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h17)) h40 (Seeds.swap_last h23))
    (fun h41 => ctx.cL36 (r3727 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h41) (Seeds.swap_last h23))

theorem t7845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h23 : W23 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch15 m
    (fun h90 => t7844 ctx m h0 h7 h17 h23 h34 h64 h71 h90 h125 h126)
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL677 (r3637 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_last h92) (Seeds.swap_last h42) (Seeds.swap_last h141) (Seeds.swap_last h7) h23)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL1 (r2045 m) h23 h94)
    (fun h95 => ctx.cL0 (r3845 m) (Seeds.swap_first h17) (Seeds.swap_last h95) h23)

theorem t7846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL276 (r1 m) h0 h7 h20 h26 h64 h125)
    (fun h21 => t7840 ctx m h7 h17 h21 h26 h42 h64 h71 h80 h99 h141 h182)
    (fun h22 => t7843 ctx m h0 h7 h17 h22 h26 h34 h64 h71 h99 h125 h126)
    (fun h23 => t7845 ctx m h0 h7 h17 h23 h34 h42 h64 h71 h80 h125 h126 h141)

theorem t7847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => ctx.cL448 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h26 (Seeds.swap_last h17) h139)
    (fun h140 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => t7846 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h80 h99 h125 h126 h141 h182)
    (fun h142 => ctx.cL20 (r2553 m) h125 (Seeds.swap_last h160) (Seeds.swap_last h142))
    (fun h143 => ctx.cL0 (r2553 m) h125 (Seeds.swap_last h160) h143)

theorem t7848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h80 : W80 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t7847 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h80 h99 h125 h126 h160 h182)
    (fun h127 => ctx.cL678 m h0 h7 h26 h34 h80 h127)
    (fun h128 => ctx.cL1 (r1249 m) (Seeds.swap_last h34) (Seeds.swap_last h128))
    (fun h129 => ctx.cL669 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h64) (Seeds.swap_last h26) (Seeds.swap_first h17) (Seeds.swap_first h7))
    (fun h130 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t7849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h71 : W71 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t7837 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h79 h99 h125 h160 h182)
    (fun h80 => t7848 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h80 h99 h125 h160 h182)
    (fun h81 => ctx.cL1 (r1809 m) h64 h81)
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => ctx.cL20 (r3129 m) (Seeds.swap_first h64) (Seeds.swap_last h83) (Seeds.swap_last h71))

theorem t7850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h99 : W99 m) (h125 : W125 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t7828 ctx m h0 h7 h17 h26 h34 h42 h64 h66 h99 h125 h160 h182)
    (fun h67 => ctx.cL662 (r62 m) h42 h26 h7 h34 (Seeds.swap_first h17) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h68 => ctx.cL0 (r747 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h68))
    (fun h69 => ctx.cL0 (r1695 m) h69 (Seeds.swap_last h64) h99)
    (fun h70 => ctx.cL20 (r3255 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => t7849 ctx m h0 h7 h17 h26 h34 h42 h64 h71 h99 h125 h160 h182)

theorem t7851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h99 : W99 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2593 m) (Seeds.swap_last h99) (Seeds.swap_first h156) h42)
    (fun h157 => ctx.cL646 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h157) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h17))
    (fun h158 => ctx.cL1 (r1251 m) (Seeds.swap_last h34) h158)
    (fun h159 => ctx.cL1 (r2553 m) h125 h159)
    (fun h160 => t7850 ctx m h0 h7 h17 h26 h34 h42 h64 h99 h125 h160 h182)
    (fun h161 => ctx.cL20 (r3771 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t7852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h42 : W42 m) (h64 : W64 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL402 (r126 m) h7 h0 h17 h64 h26 h34 h96)
    (fun h97 => ctx.cL1 (r411 m) (Seeds.swap_last h26) h97)
    (fun h98 => ctx.cL20 (r1851 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_last h98))
    (fun h99 => t7851 ctx m h0 h7 h17 h26 h34 h42 h64 h99 h125 h182)
    (fun h100 => ctx.cL404 m h0 h7 h34 h100 h125)
    (fun h101 => ctx.cL0 (r1851 m) (Seeds.swap_last h64) (Seeds.swap_last h182) (Seeds.swap_last h101))

theorem t7853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t7852 ctx m h0 h7 h17 h26 h34 h42 h64 h125 h182)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL0 (r1449 m) (Seeds.swap_first h7) h17 h44)
    (fun h45 => ctx.cL475 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h125) h34 (Seeds.swap_last h0))
    (fun h46 => ctx.cL1 (r1209 m) h34 h46)
    (fun h47 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t7854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h64 : W64 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL557 (r26 m) (Seeds.swap_last h0) h31 h26 h17 h7 h64 h182)
    (fun h32 => t7809 ctx m h0 h7 h17 h26 h32 h64 h125 h182)
    (fun h33 => ctx.cL133 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last (Seeds.swap_first h125)) h33)
    (fun h34 => t7853 ctx m h0 h7 h17 h26 h34 h64 h125 h182)
    (fun h35 => ctx.cL679 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last h17))

theorem t7855 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h52 : W52 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h86 : W86 m) (h99 : W99 m) (h184 : W184 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r443 m) (Seeds.swap_last h79) h114)
    (fun h115 => ctx.cL682 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h86) h42 h115 h52)
    (fun h116 => ctx.cL1 (r683 m) (Seeds.swap_last h86) h116)
    (fun h117 => ctx.cL321 (r63 m) h42 h26 h52 h31 (Seeds.swap_first h99) h117)
    (fun h118 => ctx.cL264 (r2919 m) (Seeds.swap_first h79) (Seeds.swap_first h64) (Seeds.swap_last h86) (Seeds.swap_first h99) h118 (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h66))
    (fun h119 => ctx.cL20 (r785 m) (Seeds.swap_first h42) h52 h119)

theorem t7856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h86 : W86 m) (h99 : W99 m) (h125 : W125 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1 (r65 m) h42 h48)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1 (r673 m) (Seeds.swap_last h50) (Seeds.swap_last h86))
    (fun h51 => ctx.cL424 (r171 m) (Seeds.swap_last h7) h79 h86 h17 (Seeds.swap_first h51) h141)
    (fun h52 => t7855 ctx m h7 h26 h31 h42 h52 h64 h66 h79 h86 h99 h184)
    (fun h53 => ctx.cL683 (r1 m) h0 h7 h26 h53 h86 h125)

theorem t7857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => t7856 ctx m h0 h7 h17 h26 h31 h42 h64 h66 h79 h86 h99 h125 h141 h184)
    (fun h87 => ctx.cL1 (r1811 m) h64 h87)
    (fun h88 => ctx.cL340 (r1489 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h88 h0 (Seeds.swap_last (Seeds.swap_first h125)) h26)
    (fun h89 => t7834 ctx m h0 h7 h17 h26 h42 h64 h79 h89 h125 h141)

theorem t7858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h66 : W66 m) (h125 : W125 m) (h127 : W127 m) (h152 : W152 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL630 (r1 m) h0 h7 h21 h26 h64 h73 h125)
    (fun h74 => ctx.cL328 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h31 h74 (Seeds.swap_first h66))
    (fun h75 => ctx.cL684 (r940 m) (Seeds.swap_last h21) h152 (Seeds.swap_last h17) h31 (Seeds.swap_last h75) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h76 => ctx.cL685 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h152 h31 h76)
    (fun h77 => ctx.cL18 (r1000 m) h127 h152 (Seeds.swap_last h77))

theorem t7859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h64 : W64 m) (h66 : W66 m) (h83 : W83 m) (h125 : W125 m) (h127 : W127 m) (h141 : W141 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r941 m) (Seeds.swap_last h21) (Seeds.swap_last h150))
    (fun h151 => ctx.cL478 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h17) h151 h141 (Seeds.swap_last h83) (Seeds.swap_first h42))
    (fun h152 => t7858 ctx m h0 h7 h17 h21 h26 h31 h64 h66 h125 h127 h152)
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => ctx.cL309 (r1661 m) (Seeds.swap_last (Seeds.swap_first h21)) h154 (Seeds.swap_last h17) h141 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h155 => ctx.cL481 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h155)) h141 (Seeds.swap_last h83) (Seeds.swap_first h42))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t7854 ctx, t7857 ctx, t7859 ctx⟩

end SevenDirections.Checked.B99
