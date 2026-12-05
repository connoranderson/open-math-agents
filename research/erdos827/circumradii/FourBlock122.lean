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
import FourLabels37
import FourLabels39
import FourLabels41
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 123. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B122

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL552 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W180 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL622 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W83 m → False
  cL544 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W141 m → W185 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL553 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W125 m → W180 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL658 : ∀ m : Model G, W0 m → W8 m → W29 m → W35 m → W66 m → W124 m → False
  cL703 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W70 m → W79 m → False
  cL913 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W142 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL833 : ∀ m : Model G, W0 m → W7 m → W29 m → W122 m → W128 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL884 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W159 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL803 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W69 m → W185 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL911 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W99 m → W126 m → False
  cL885 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W157 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL862 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W70 m → W139 m → False
  cL889 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W140 m → W183 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL858 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W67 m → False
  cL734 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W96 m → W131 m → False
  cL872 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W100 m → False
  cL759 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W129 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL846 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W126 m → False
  cL731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W130 m → False
  cL864 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W185 m → False
  cL910 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W142 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL843 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W139 m → W160 m → False
  cL912 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W65 m → W142 m → False
  cL839 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W65 m → W124 m → False
  cL730 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W70 m → W131 m → False
  cL918 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W158 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL863 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W131 m → W143 m → False
  cL906 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W130 m → W185 m → False
  cL916 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W83 m → W127 m → False
  cL888 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W80 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL883 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W159 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL842 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W141 m → False
  cL852 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W101 m → W125 m → False
  cL878 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W96 m → W125 m → False
  cL917 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W120 m → W130 m → False
  cL909 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W120 m → W185 m → False
  cL914 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W131 m → W161 m → False
  cL798 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W143 m → W182 m → False
  cL887 : ∀ m : Model G, W0 m → W7 m → W29 m → W45 m → W96 m → W124 m → False
  cL868 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W141 m → W156 m → False
  cL890 : ∀ m : Model G, W0 m → W7 m → W29 m → W96 m → W124 m → W142 m → False
  cL879 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W81 m → W126 m → False
  cL786 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W67 m → W124 m → False
  cL802 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W124 m → W129 m → False
  cL860 : ∀ m : Model G, W0 m → W7 m → W42 m → W126 m → W143 m → W180 m → False
  cL869 : ∀ m : Model G, W0 m → W7 m → W43 m → W120 m → W140 m → W156 m → False
  cL855 : ∀ m : Model G, W0 m → W7 m → W43 m → W121 m → W130 m → W139 m → False
  cL856 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W127 m → W185 m → False
  cL836 : ∀ m : Model G, W0 m → W8 m → W32 m → W83 m → W129 m → W139 m → False
  cL901 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W98 m → W185 m → False
  cL915 : ∀ m : Model G, W0 m → W8 m → W35 m → W80 m → W138 m → W157 m → False
  cL801 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → W101 m → False
  cL880 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W69 m → False
  cL758 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W124 m → False
  cL727 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W65 m → W124 m → False
  cL800 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W45 m → W65 m → W98 m → False
  cL787 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W45 m → W65 m → W127 m → False
  cL799 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W69 m → W79 m → W130 m → False
  cL841 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W66 m → W81 m → W184 m → False
  cL848 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W67 m → W129 m → W138 m → False
  cL903 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W69 m → W127 m → False
  cL907 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W67 m → W129 m → False
  cL904 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W47 m → W69 m → W157 m → False
  cL854 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W43 m → W101 m → False
  cL871 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W143 m → False
  cL845 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W157 m → False
  cL873 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W160 m → False
  cL844 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W65 m → W68 m → False
  cL874 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W42 m → W99 m → False
  cL867 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W65 m → W120 m → False
  cL882 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W45 m → W70 m → W131 m → False
  cL793 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W65 m → W70 m → False
  cL875 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W43 m → W65 m → False
  cL876 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W43 m → W124 m → False
  cL894 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W80 m → False
  cL895 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W81 m → False
  cL896 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W82 m → False
  cL877 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W127 m → False
  cL891 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W158 m → False
  cL892 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W159 m → False
  cL893 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W160 m → False
  cL905 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W65 m → W101 m → False
  cL840 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W65 m → W124 m → False
  cL838 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W63 m → W80 m → W120 m → False
  cL785 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W143 m → False
  cL861 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W69 m → W124 m → W183 m → False
  cL847 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W65 m → W158 m → False
  cL865 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W124 m → W139 m → False
  cL794 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W66 m → W129 m → W139 m → False
  cL837 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W47 m → W129 m → W139 m → False
  cL902 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W122 m → W129 m → W142 m → False
  cL870 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W125 m → W130 m → W141 m → False
  cL851 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W66 m → W121 m → W131 m → False
  cL886 : ∀ m : Model G, W0 m → W7 m → W29 m → W43 m → W96 m → W124 m → W140 m → False
  cL849 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W45 m → W79 m → W121 m → W138 m → False
  cL749 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W43 m → W65 m → W98 m → False
  cL850 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W64 m → W66 m → W121 m → W129 m → False
  ct9475 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W27 m → W37 m → W65 m → W87 m → W124 m → False
  ct9480 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W37 m → W49 m → W65 m → W75 m → W88 m → W107 m → W124 m → W132 m → W165 m → W190 m → False
  ct9484 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W27 m → W37 m → W49 m → W54 m → W65 m → W75 m → W88 m → W107 m → W124 m → W133 m → W190 m → False
  ct9485 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W37 m → W49 m → W57 m → W75 m → W88 m → W133 m → W144 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct9506 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W27 m → W65 m → W124 m → False
  ct9532 : ∀ m : Model G, W0 m → W7 m → W15 m → W22 m → W27 m → W37 m → W65 m → W124 m → False
  ct9547 : ∀ m : Model G, W0 m → W7 m → W15 m → W22 m → W27 m → W38 m → W65 m → W124 m → False
  ct9559 : ∀ m : Model G, W0 m → W7 m → W15 m → W22 m → W27 m → W41 m → W49 m → W65 m → W124 m → W190 m → False
  ct9568 : ∀ m : Model G, W0 m → W7 m → W15 m → W22 m → W27 m → W41 m → W50 m → W65 m → W73 m → W87 m → W107 m → W124 m → W135 m → W190 m → False

theorem t9486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h37 : W37 m) (h49 : W49 m) (h59 : W59 m) (h75 : W75 m) (h88 : W88 m) (h133 : W133 m) (h144 : W144 m) : False :=
  branch15 m
    (fun h90 => ctx.cL836 (r1556 m) (Seeds.swap_last (Seeds.swap_first h90)) h75 (Seeds.swap_first h15) (Seeds.swap_first h133) (Seeds.swap_first h59) (Seeds.swap_last h37))
    (fun h91 => ctx.cL837 (r723 m) (Seeds.swap_first h0) h15 h20 h37 (Seeds.swap_last h59) h75 h91)
    (fun h92 => ctx.cL1 (r629 m) (Seeds.swap_last h20) h92)
    (fun h93 => ctx.cL838 (r4573 m) (Seeds.swap_first h88) (Seeds.swap_last (Seeds.swap_first h20)) (Seeds.swap_last h93) (Seeds.swap_last (Seeds.swap_first h144)) (Seeds.swap_last h49) (Seeds.swap_first h59) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h94 => ctx.cL1 (r2057 m) h88 h94)
    (fun h95 => ctx.cL1 (r4201 m) h59 h95)

theorem t9487 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h133 : W133 m) (h144 : W144 m) (h190 : W190 m) : False :=
  branch9 m
    (fun h54 => ctx.ct9484 m h0 h7 h15 h20 h27 h37 h49 h54 h65 h75 h88 h107 h124 h133 h190)
    (fun h55 => ctx.cL833 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h107)) h49 h55)
    (fun h56 => ctx.cL1 (r605 m) h20 h56)
    (fun h57 => ctx.ct9485 m h0 h7 h15 h20 h37 h49 h57 h75 h88 h133 h144)
    (fun h58 => ctx.cL18 (r857 m) h15 h58 h88)
    (fun h59 => t9486 ctx m h0 h7 h15 h20 h37 h49 h59 h75 h88 h133 h144)

theorem t9488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h133 : W133 m) (h165 : W165 m) (h190 : W190 m) : False :=
  branch24 m
    (fun h144 => t9487 ctx m h0 h7 h15 h20 h27 h37 h49 h65 h75 h88 h107 h124 h133 h144 h190)
    (fun h145 => ctx.cL0 (r2385 m) (Seeds.swap_last (Seeds.swap_first h133)) h165 (Seeds.swap_last h145))
    (fun h146 => ctx.cL0 (r1359 m) h146 (Seeds.swap_last h133) (Seeds.swap_first h190))
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h149 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))

theorem t9489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h165 : W165 m) (h190 : W190 m) : False :=
  branch22 m
    (fun h132 => ctx.ct9480 m h0 h7 h15 h20 h37 h49 h65 h75 h88 h107 h124 h132 h165 h190)
    (fun h133 => t9488 ctx m h0 h7 h15 h20 h27 h37 h49 h65 h75 h88 h107 h124 h133 h165 h190)
    (fun h134 => ctx.cL0 (r5 m) h0 h20 h134)
    (fun h135 => ctx.cL0 (r1725 m) h135 (Seeds.swap_last h124) h165)
    (fun h136 => ctx.cL20 (r3285 m) (Seeds.swap_first h165) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h136)))
    (fun h137 => ctx.cL1 (r2817 m) (Seeds.swap_last h137) h190)

theorem t9490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => ctx.cL20 (r3109 m) (Seeds.swap_last (Seeds.swap_first h163)) (Seeds.swap_first h49) (Seeds.swap_first h37))
    (fun h164 => ctx.cL329 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_first h37) h164 h49)
    (fun h165 => t9489 ctx m h0 h7 h15 h20 h27 h37 h49 h65 h75 h88 h107 h124 h165 h190)
    (fun h166 => ctx.cL1 (r2841 m) (Seeds.swap_last h166) (Seeds.swap_last h190))
    (fun h167 => ctx.cL20 (r3517 m) h167 (Seeds.swap_last (Seeds.swap_first h49)) (Seeds.swap_last (Seeds.swap_first h37)))

theorem t9491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h103 => ctx.cL1 (r459 m) (Seeds.swap_last h49) (Seeds.swap_last h103))
    (fun h104 => ctx.cL749 (r1 m) h0 h7 h20 h27 h37 h49 h65 h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r2531 m) h65 (Seeds.swap_last h106) (Seeds.swap_last h88))
    (fun h107 => t9490 ctx m h0 h7 h15 h20 h27 h37 h49 h65 h75 h88 h107 h124 h190)

theorem t9492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h32 : W32 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h103 : W103 m) (h167 : W167 m) : False :=
  branch16 m
    (fun h96 => ctx.cL839 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h167)) h51)
    (fun h97 => ctx.cL1 (r425 m) h97 h103)
    (fun h98 => ctx.cL1 (r531 m) (Seeds.swap_last h32) h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL840 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) (Seeds.swap_last h32) h103 h100 (Seeds.swap_last (Seeds.swap_first h167)) h51)
    (fun h101 => ctx.cL455 (r722 m) (Seeds.swap_first h0) h15 h7 h32 h65 (Seeds.swap_first h101))

theorem t9493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h20 : W20 m) (h34 : W34 m) (h37 : W37 m) (h54 : W54 m) (h75 : W75 m) (h124 : W124 m) (h136 : W136 m) (h144 : W144 m) (h190 : W190 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r913 m) (Seeds.swap_last h15) (Seeds.swap_last h126))
    (fun h127 => ctx.cL841 (r1210 m) h34 (Seeds.swap_first h54) (Seeds.swap_last h15) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) h20 (Seeds.swap_first h75))
    (fun h128 => ctx.cL1 (r1249 m) (Seeds.swap_last h34) (Seeds.swap_last h128))
    (fun h129 => ctx.cL832 (r812 m) (Seeds.swap_first h54) h34 h15 h37 (Seeds.swap_first h129) (Seeds.swap_first h136))
    (fun h130 => ctx.cL28 (r1671 m) (Seeds.swap_last (Seeds.swap_first h144)) h136 h124 h130 (Seeds.swap_first h190))
    (fun h131 => ctx.cL793 (r723 m) (Seeds.swap_first h0) h15 h20 h34 h37 h131 h136)

theorem t9494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h34 : W34 m) (h37 : W37 m) (h51 : W51 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h136 : W136 m) (h144 : W144 m) (h167 : W167 m) (h190 : W190 m) : False :=
  branch9 m
    (fun h54 => t9493 ctx m h0 h15 h20 h34 h37 h54 h75 h124 h136 h144 h190)
    (fun h55 => ctx.cL794 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h88 (Seeds.swap_first h144) h51 h55)
    (fun h56 => ctx.cL781 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_first h37) (Seeds.swap_last h34) (Seeds.swap_last h167) h51 h56)
    (fun h57 => ctx.cL1 (r1211 m) h34 h57)
    (fun h58 => ctx.cL18 (r857 m) h15 h58 h88)
    (fun h59 => ctx.cL759 (r723 m) (Seeds.swap_first h0) h15 h20 h34 (Seeds.swap_last h59) h75)

theorem t9495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h20 : W20 m) (h35 : W35 m) (h37 : W37 m) (h67 : W67 m) (h75 : W75 m) (h88 : W88 m) (h136 : W136 m) : False :=
  branch9 m
    (fun h54 => ctx.cL842 (r114 m) (Seeds.swap_last h54) h20 h15 (Seeds.swap_first h35) (Seeds.swap_last h67) (Seeds.swap_first h136))
    (fun h55 => ctx.cL0 (r2183 m) (Seeds.swap_first h37) h35 h55)
    (fun h56 => ctx.cL1 (r605 m) h20 h56)
    (fun h57 => ctx.cL843 (r2200 m) (Seeds.swap_first h67) (Seeds.swap_first h75) (Seeds.swap_last h0) h35 (Seeds.swap_last h20) (Seeds.swap_first h57))
    (fun h58 => ctx.cL18 (r857 m) h15 h58 h88)
    (fun h59 => ctx.cL20 (r2183 m) (Seeds.swap_first h37) h35 (Seeds.swap_first h59))

theorem t9496 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h35 : W35 m) (h37 : W37 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h136 : W136 m) : False :=
  branch11 m
    (fun h66 => ctx.cL617 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h15 h66)
    (fun h67 => t9495 ctx m h0 h15 h20 h35 h37 h67 h75 h88 h136)
    (fun h68 => ctx.cL844 m h0 h7 h15 h27 h35 h65 h68)
    (fun h69 => ctx.cL1 (r1697 m) h69 h75)
    (fun h70 => ctx.cL785 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h7 h65 (Seeds.swap_last h70))
    (fun h71 => ctx.cL1 (r2641 m) h35 h71)

theorem t9497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h103 : W103 m) (h124 : W124 m) (h136 : W136 m) (h144 : W144 m) (h167 : W167 m) (h190 : W190 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1 (r257 m) h31 h37)
    (fun h32 => t9492 ctx m h0 h7 h15 h27 h32 h37 h51 h65 h103 h167)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => t9494 ctx m h0 h7 h15 h20 h27 h34 h37 h51 h75 h88 h124 h136 h144 h167 h190)
    (fun h35 => t9496 ctx m h0 h7 h15 h20 h27 h35 h37 h65 h75 h88 h124 h136)

theorem t9498 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h103 : W103 m) (h124 : W124 m) (h136 : W136 m) (h144 : W144 m) (h190 : W190 m) : False :=
  branch27 m
    (fun h162 => ctx.cL329 (r4743 m) (Seeds.swap_first h190) (Seeds.swap_last (Seeds.swap_first h136)) (Seeds.swap_last (Seeds.swap_first h162)) (Seeds.swap_last h124))
    (fun h163 => ctx.cL20 (r3069 m) (Seeds.swap_first h163) (Seeds.swap_first h124) (Seeds.swap_first h136))
    (fun h164 => ctx.cL20 (r4503 m) (Seeds.swap_first h164) (Seeds.swap_first h136) (Seeds.swap_first h124))
    (fun h165 => ctx.cL20 (r3285 m) (Seeds.swap_first h165) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h136)))
    (fun h166 => ctx.cL20 (r4719 m) (Seeds.swap_first h166) (Seeds.swap_last (Seeds.swap_first h136)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h167 => t9497 ctx m h0 h7 h15 h20 h27 h37 h51 h65 h75 h88 h103 h124 h136 h144 h167 h190)

theorem t9499 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h103 : W103 m) (h124 : W124 m) (h136 : W136 m) (h190 : W190 m) : False :=
  branch24 m
    (fun h144 => t9498 ctx m h0 h7 h15 h20 h27 h37 h51 h65 h75 h88 h103 h124 h136 h144 h190)
    (fun h145 => ctx.cL1 (r1177 m) (Seeds.swap_last h51) (Seeds.swap_last h145))
    (fun h146 => ctx.cL799 (r127 m) h7 h0 (Seeds.swap_last h20) (Seeds.swap_first h65) h51 h37 h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL1 (r2073 m) h136 h148)
    (fun h149 => ctx.cL0 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_last h149) h136)

theorem t9500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h103 : W103 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch22 m
    (fun h132 => ctx.cL786 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h20 h51 h132 h65)
    (fun h133 => ctx.cL787 (r1 m) h0 h7 h20 h27 h51 h65 h133)
    (fun h134 => ctx.cL0 (r5 m) h0 h20 h134)
    (fun h135 => ctx.cL20 (r601 m) h20 (Seeds.swap_last h37) (Seeds.swap_last h135))
    (fun h136 => t9499 ctx m h0 h7 h15 h20 h27 h37 h51 h65 h75 h88 h103 h124 h136 h190)
    (fun h137 => ctx.cL1 (r2817 m) (Seeds.swap_last h137) h190)

theorem t9501 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h103 => t9500 ctx m h0 h7 h15 h20 h27 h37 h51 h65 h75 h88 h103 h124 h190)
    (fun h104 => ctx.cL800 (r1 m) h0 h7 h20 h27 h51 h65 h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r2531 m) h65 (Seeds.swap_last h106) (Seeds.swap_last h88))
    (fun h107 => ctx.cL801 (r1 m) h0 h7 h20 h27 h37 h51 h107)

theorem t9502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch8 m
    (fun h48 => ctx.cL716 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 (Seeds.swap_first h48) h65)
    (fun h49 => t9491 ctx m h0 h7 h15 h20 h27 h37 h49 h65 h75 h88 h124 h190)
    (fun h50 => ctx.cL1 (r603 m) h20 h50)
    (fun h51 => t9501 ctx m h0 h7 h15 h20 h27 h37 h51 h65 h75 h88 h124 h190)
    (fun h52 => ctx.cL20 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h88 h52)
    (fun h53 => ctx.cL802 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h20 (Seeds.swap_last h53) h65 (Seeds.swap_first h75))

theorem t9503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1779 m) (Seeds.swap_last h75) (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => ctx.cL1 (r2115 m) (Seeds.swap_last h88) (Seeds.swap_last h188))
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => t9502 ctx m h0 h7 h15 h20 h27 h37 h65 h75 h88 h124 h190)
    (fun h191 => ctx.cL803 (r1 m) h0 h7 h20 h27 h75 h191)

theorem t9504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h88 : W88 m) (h124 : W124 m) : False :=
  branch12 m
    (fun h72 => ctx.cL748 (r1 m) h0 h7 h20 h27 h72 h88)
    (fun h73 => ctx.cL1 (r337 m) (Seeds.swap_last h37) (Seeds.swap_last h73))
    (fun h74 => ctx.cL1 (r625 m) (Seeds.swap_last h20) h74)
    (fun h75 => t9503 ctx m h0 h7 h15 h20 h27 h37 h65 h75 h88 h124)
    (fun h76 => ctx.cL1 (r2049 m) h76 h88)
    (fun h77 => ctx.cL20 (r4575 m) (Seeds.swap_first h88) (Seeds.swap_last (Seeds.swap_first h77)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t9505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL715 (r127 m) h7 h0 (Seeds.swap_last h20) (Seeds.swap_first h65) h85 h37)
    (fun h86 => ctx.cL1 (r627 m) (Seeds.swap_last h20) h86)
    (fun h87 => ctx.ct9475 m h0 h7 h15 h20 h27 h37 h65 h87 h124)
    (fun h88 => t9504 ctx m h0 h7 h15 h20 h27 h37 h65 h88 h124)
    (fun h89 => ctx.cL804 (r127 m) h7 h0 (Seeds.swap_last h20) (Seeds.swap_first h65) h89 h37)

theorem t9506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => t9505 ctx m h0 h7 h15 h20 h27 h37 h65 h124)
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h41 => ctx.cL727 (r1 m) h0 h7 h20 h27 h41 h65 h124)

theorem t9507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h51 : W51 m) (h75 : W75 m) (h86 : W86 m) (h91 : W91 m) (h133 : W133 m) (h144 : W144 m) : False :=
  branch9 m
    (fun h54 => ctx.cL849 (r835 m) (Seeds.swap_last (Seeds.swap_first h54)) h22 h51 h15 h7 (Seeds.swap_last h144) (Seeds.swap_last h91) h86)
    (fun h55 => ctx.cL1 (r577 m) (Seeds.swap_last h55) (Seeds.swap_last h91))
    (fun h56 => ctx.cL850 (r4445 m) (Seeds.swap_first h22) (Seeds.swap_first h56) (Seeds.swap_last h51) (Seeds.swap_last h144) (Seeds.swap_last h91) (Seeds.swap_first h86) h15 h7)
    (fun h57 => ctx.cL186 (r723 m) (Seeds.swap_first h0) h15 h22 h57 h133 h75)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL851 (r1347 m) (Seeds.swap_last h22) (Seeds.swap_last h144) (Seeds.swap_last h51) (Seeds.swap_last (Seeds.swap_first h59)) h15 (Seeds.swap_first h86) (Seeds.swap_last h91))

theorem t9508 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h93 : W93 m) (h103 : W103 m) (h188 : W188 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL25 (r1779 m) (Seeds.swap_last h75) h188 (Seeds.swap_last h65) (Seeds.swap_first h86) h79)
    (fun h80 => ctx.cL852 (r2101 m) h188 (Seeds.swap_last h75) (Seeds.swap_first h86) (Seeds.swap_last h93) h80 (Seeds.swap_last (Seeds.swap_first h103)))
    (fun h81 => ctx.cL18 (r1575 m) (Seeds.swap_first h15) h81 h51)
    (fun h82 => ctx.cL1 (r1937 m) h82 h93)
    (fun h83 => ctx.cL35 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) h93 (Seeds.swap_last h83))

theorem t9509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h133 : W133 m) (h144 : W144 m) (h188 : W188 m) : False :=
  branch15 m
    (fun h90 => ctx.cL848 (r723 m) (Seeds.swap_first h0) h15 h22 h37 h133 h75 h90)
    (fun h91 => t9507 ctx m h0 h7 h15 h22 h51 h75 h86 h91 h133 h144)
    (fun h92 => ctx.cL1 (r641 m) h86 h92)
    (fun h93 => t9508 ctx m h7 h15 h51 h65 h75 h86 h93 h103 h188)
    (fun h94 => ctx.cL0 (r857 m) h15 (Seeds.swap_last h22) h94)
    (fun h95 => ctx.cL20 (r857 m) h15 (Seeds.swap_last h22) (Seeds.swap_last h95))

theorem t9510 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h133 : W133 m) (h144 : W144 m) (h166 : W166 m) : False :=
  branch31 m
    (fun h186 => ctx.cL0 (r951 m) (Seeds.swap_last h144) h133 (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => t9509 ctx m h0 h7 h15 h22 h37 h51 h65 h75 h86 h103 h133 h144 h188)
    (fun h189 => ctx.cL20 (r951 m) (Seeds.swap_last h144) h133 (Seeds.swap_first h189))
    (fun h190 => ctx.cL1 (r2841 m) (Seeds.swap_last h166) (Seeds.swap_last h190))
    (fun h191 => ctx.cL853 (r2290 m) (Seeds.swap_first h27) (Seeds.swap_first h37) (Seeds.swap_last h191) h51 h7)

theorem t9511 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h133 : W133 m) (h144 : W144 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1065 m) (Seeds.swap_last h133) (Seeds.swap_last h162))
    (fun h163 => ctx.cL1 (r1179 m) (Seeds.swap_last h51) (Seeds.swap_last h163))
    (fun h164 => ctx.cL847 (r1 m) h0 h7 h22 h37 h51 h65 h164)
    (fun h165 => ctx.cL20 (r3099 m) (Seeds.swap_last (Seeds.swap_first h51)) (Seeds.swap_first h165) h37)
    (fun h166 => t9510 ctx m h0 h7 h15 h22 h27 h37 h51 h65 h75 h86 h103 h124 h133 h144 h166)
    (fun h167 => ctx.cL329 (r1629 m) (Seeds.swap_first h144) h124 h133 h167)

theorem t9512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h133 : W133 m) : False :=
  branch24 m
    (fun h144 => t9511 ctx m h0 h7 h15 h22 h27 h37 h51 h65 h75 h86 h103 h124 h133 h144)
    (fun h145 => ctx.cL1 (r1177 m) (Seeds.swap_last h51) (Seeds.swap_last h145))
    (fun h146 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL342 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h148 h51)
    (fun h149 => ctx.cL854 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h22 h51 h149)

theorem t9513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) : False :=
  branch22 m
    (fun h132 => ctx.cL846 (r1 m) h0 h7 h22 h27 h65 h132)
    (fun h133 => t9512 ctx m h0 h7 h15 h22 h27 h37 h51 h65 h75 h86 h103 h124 h133)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL329 (r29 m) (Seeds.swap_last h0) h37 h22 (Seeds.swap_first h135))
    (fun h136 => ctx.cL731 (r1 m) h0 h7 h22 h27 h65 h136)
    (fun h137 => ctx.cL855 (r2290 m) (Seeds.swap_first h27) (Seeds.swap_first h37) h137 h51 h7 h22)

theorem t9514 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h51 : W51 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) : False :=
  branch12 m
    (fun h72 => ctx.cL703 (r258 m) h37 (Seeds.swap_last h0) (Seeds.swap_first h27) h72 h22 h51 h7)
    (fun h73 => ctx.cL1 (r337 m) (Seeds.swap_last h37) (Seeds.swap_last h73))
    (fun h74 => ctx.cL1 (r633 m) h74 h86)
    (fun h75 => t9513 ctx m h0 h7 h15 h22 h27 h37 h51 h65 h75 h86 h103 h124)
    (fun h76 => ctx.cL856 (r1322 m) h22 (Seeds.swap_last h51) h37 h7 (Seeds.swap_first h76) (Seeds.swap_first h65))
    (fun h77 => ctx.cL20 (r4359 m) (Seeds.swap_first h86) (Seeds.swap_first h77) (Seeds.swap_first h65))

theorem t9515 (ctx : Inputs G) (m : Model G) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h119 : W119 m) (h166 : W166 m) (h188 : W188 m) : False :=
  branch34 m
    (fun h204 => ctx.cL781 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h103) (Seeds.swap_first h119) h75 (Seeds.swap_last (Seeds.swap_first h188)) (Seeds.swap_last (Seeds.swap_first h204)))
    (fun h205 => ctx.cL785 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h103) (Seeds.swap_first h119) h75 (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h188)) (Seeds.swap_last h205))
    (fun h206 => ctx.cL1 (r2843 m) (Seeds.swap_last h166) h206)
    (fun h207 => ctx.cL798 (r1779 m) (Seeds.swap_last h75) h188 (Seeds.swap_last h65) h103 h207 (Seeds.swap_first h119))
    (fun h208 => ctx.cL839 (r3483 m) h53 (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last (Seeds.swap_first h119)) h208 (Seeds.swap_last h27) (Seeds.swap_last h37))
    (fun h209 => ctx.cL1 (r4301 m) (Seeds.swap_last h119) (Seeds.swap_last h209))

theorem t9516 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h54 : W54 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h144 : W144 m) (h166 : W166 m) (h188 : W188 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r473 m) (Seeds.swap_last h103) (Seeds.swap_last h114))
    (fun h115 => ctx.cL860 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h144) (Seeds.swap_first h54) (Seeds.swap_last h53) h115)
    (fun h116 => ctx.cL1 (r683 m) (Seeds.swap_last h86) h116)
    (fun h117 => ctx.cL861 (r4801 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h86)) (Seeds.swap_last h117) (Seeds.swap_last h144) (Seeds.swap_last h54) (Seeds.swap_last h7) h15)
    (fun h118 => ctx.cL1 (r3485 m) h53 h118)
    (fun h119 => t9515 ctx m h27 h37 h53 h65 h75 h86 h103 h119 h166 h188)

theorem t9517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h133 : W133 m) (h144 : W144 m) (h166 : W166 m) (h188 : W188 m) : False :=
  branch9 m
    (fun h54 => t9516 ctx m h7 h15 h27 h37 h53 h54 h65 h75 h86 h103 h144 h166 h188)
    (fun h55 => ctx.cL658 (r1345 m) (Seeds.swap_last h22) (Seeds.swap_last h133) h37 h55 h15 (Seeds.swap_last h75))
    (fun h56 => ctx.cL862 (r853 m) h15 (Seeds.swap_first h0) (Seeds.swap_last h22) h133 h56 h75)
    (fun h57 => ctx.cL186 (r723 m) (Seeds.swap_first h0) h15 h22 h57 h133 h75)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL863 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h86 (Seeds.swap_last h59) (Seeds.swap_last h53))

theorem t9518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h133 : W133 m) (h144 : W144 m) (h166 : W166 m) : False :=
  branch31 m
    (fun h186 => ctx.cL0 (r951 m) (Seeds.swap_last h144) h133 (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => t9517 ctx m h0 h7 h15 h22 h27 h37 h53 h65 h75 h86 h103 h133 h144 h166 h188)
    (fun h189 => ctx.cL20 (r951 m) (Seeds.swap_last h144) h133 (Seeds.swap_first h189))
    (fun h190 => ctx.cL1 (r2841 m) (Seeds.swap_last h166) (Seeds.swap_last h190))
    (fun h191 => ctx.cL864 (r1 m) h0 h7 h22 h27 h65 h191)

theorem t9519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h133 : W133 m) (h144 : W144 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1065 m) (Seeds.swap_last h133) (Seeds.swap_last h162))
    (fun h163 => ctx.cL20 (r339 m) (Seeds.swap_last h37) h103 h163)
    (fun h164 => ctx.cL859 (r2290 m) (Seeds.swap_first h27) (Seeds.swap_first h37) h164 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h75) h7)
    (fun h165 => ctx.cL20 (r3507 m) (Seeds.swap_last h53) (Seeds.swap_last (Seeds.swap_first h165)) (Seeds.swap_last h37))
    (fun h166 => t9518 ctx m h0 h7 h15 h22 h27 h37 h53 h65 h75 h86 h103 h124 h133 h144 h166)
    (fun h167 => ctx.cL329 (r1629 m) (Seeds.swap_first h144) h124 h133 h167)

theorem t9520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h133 : W133 m) : False :=
  branch24 m
    (fun h144 => t9519 ctx m h0 h7 h15 h22 h27 h37 h53 h65 h75 h86 h103 h124 h133 h144)
    (fun h145 => ctx.cL865 (r1 m) h0 h7 h22 h37 h75 h124 h145)
    (fun h146 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL20 (r4825 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h148)) (Seeds.swap_last h7))
    (fun h149 => ctx.cL1 (r3505 m) (Seeds.swap_last h53) h149)

theorem t9521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) : False :=
  branch22 m
    (fun h132 => ctx.cL858 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 (Seeds.swap_last h53) h132)
    (fun h133 => t9520 ctx m h0 h7 h15 h22 h27 h37 h53 h65 h75 h86 h103 h124 h133)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL329 (r29 m) (Seeds.swap_last h0) h37 h22 (Seeds.swap_first h135))
    (fun h136 => ctx.cL731 (r1 m) h0 h7 h22 h27 h65 h136)
    (fun h137 => ctx.cL866 (r2814 m) (Seeds.swap_last h137) (Seeds.swap_last (Seeds.swap_first h75)) (Seeds.swap_last (Seeds.swap_first h37)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124) (Seeds.swap_first h7))

theorem t9522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h53 : W53 m) (h56 : W56 m) (h103 : W103 m) (h124 : W124 m) (h145 : W145 m) (h164 : W164 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 m h0 h7 h15 h27 h42 h124)
    (fun h43 => ctx.cL0 (r2897 m) (Seeds.swap_first h43) h53 h56)
    (fun h44 => ctx.cL65 (r3483 m) h53 (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last h27) (Seeds.swap_last h44) (Seeds.swap_first h56))
    (fun h45 => ctx.cL70 (r1095 m) h45 (Seeds.swap_last h27) (Seeds.swap_last h164) h56 (Seeds.swap_first h103))
    (fun h46 => ctx.cL868 (r3103 m) (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_last h53) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h46) (Seeds.swap_first h56) h15)
    (fun h47 => ctx.cL20 (r4343 m) (Seeds.swap_first h56) (Seeds.swap_first h53) (Seeds.swap_first h47))

theorem t9523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h32 : W32 m) (h37 : W37 m) (h53 : W53 m) (h57 : W57 m) (h124 : W124 m) (h145 : W145 m) (h164 : W164 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 m h0 h7 h15 h27 h42 h124)
    (fun h43 => ctx.cL869 (r3103 m) (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_last h53) (Seeds.swap_first h43) (Seeds.swap_last h22) (Seeds.swap_last h57) h15)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => ctx.cL870 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) (Seeds.swap_last h32) h164 (Seeds.swap_first h53) h57 h45)
    (fun h46 => ctx.cL1 (r1217 m) h46 h57)
    (fun h47 => ctx.cL20 (r3743 m) (Seeds.swap_first h57) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h53)))

theorem t9524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h57 : W57 m) (h103 : W103 m) (h124 : W124 m) (h145 : W145 m) (h164 : W164 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1 (r257 m) h31 h37)
    (fun h32 => t9523 ctx m h0 h7 h15 h22 h27 h32 h37 h53 h57 h124 h145 h164)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL1 (r1211 m) h34 h57)
    (fun h35 => ctx.cL243 (r4827 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_last (Seeds.swap_first h103)) (Seeds.swap_last h57) (Seeds.swap_last h35))

theorem t9525 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h76 : W76 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h137 : W137 m) (h145 : W145 m) (h164 : W164 m) : False :=
  branch9 m
    (fun h54 => ctx.cL733 (r723 m) (Seeds.swap_first h0) h15 h22 (Seeds.swap_first h54) h137 h76)
    (fun h55 => ctx.cL553 (r4735 m) (Seeds.swap_last (Seeds.swap_first h137)) (Seeds.swap_last (Seeds.swap_first h76)) (Seeds.swap_last (Seeds.swap_first h37)) (Seeds.swap_last h55) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h15))
    (fun h56 => t9522 ctx m h0 h7 h15 h27 h53 h56 h103 h124 h145 h164)
    (fun h57 => t9524 ctx m h0 h7 h15 h22 h27 h37 h53 h57 h103 h124 h145 h164)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL863 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h86 (Seeds.swap_last h59) (Seeds.swap_last h53))

theorem t9526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h76 : W76 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h137 : W137 m) (h145 : W145 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => ctx.cL1 (r1185 m) (Seeds.swap_last h145) (Seeds.swap_last h163))
    (fun h164 => t9525 ctx m h0 h7 h15 h22 h27 h37 h53 h76 h86 h103 h124 h137 h145 h164)
    (fun h165 => ctx.cL20 (r3507 m) (Seeds.swap_last h53) (Seeds.swap_last (Seeds.swap_first h165)) (Seeds.swap_last h37))
    (fun h166 => ctx.cL1 (r2793 m) h137 h166)
    (fun h167 => ctx.cL20 (r4713 m) (Seeds.swap_first h137) (Seeds.swap_last (Seeds.swap_first h167)) (Seeds.swap_last h124))

theorem t9527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h76 : W76 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) (h137 : W137 m) : False :=
  branch24 m
    (fun h144 => ctx.cL734 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h144 h76)
    (fun h145 => t9526 ctx m h0 h7 h15 h22 h27 h37 h53 h76 h86 h103 h124 h137 h145)
    (fun h146 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL20 (r4825 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h148)) (Seeds.swap_last h7))
    (fun h149 => ctx.cL20 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_last h149) (Seeds.swap_last h137))

theorem t9528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h76 : W76 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) : False :=
  branch22 m
    (fun h132 => ctx.cL858 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 (Seeds.swap_last h53) h132)
    (fun h133 => ctx.cL867 (r28 m) (Seeds.swap_last h0) h37 h27 h22 (Seeds.swap_first h53) h76 h133)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL329 (r29 m) (Seeds.swap_last h0) h37 h22 (Seeds.swap_first h135))
    (fun h136 => ctx.cL1 (r2089 m) (Seeds.swap_last h76) (Seeds.swap_last h136))
    (fun h137 => t9527 ctx m h0 h7 h15 h22 h27 h37 h53 h76 h86 h103 h124 h137)

theorem t9529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) : False :=
  branch12 m
    (fun h72 => ctx.cL857 (r1 m) h0 h7 h22 h27 h65 h72)
    (fun h73 => ctx.cL1 (r337 m) (Seeds.swap_last h37) (Seeds.swap_last h73))
    (fun h74 => ctx.cL1 (r633 m) h74 h86)
    (fun h75 => t9521 ctx m h0 h7 h15 h22 h27 h37 h53 h65 h75 h86 h103 h124)
    (fun h76 => t9528 ctx m h0 h7 h15 h22 h27 h37 h53 h76 h86 h103 h124)
    (fun h77 => ctx.cL20 (r4359 m) (Seeds.swap_first h86) (Seeds.swap_first h77) (Seeds.swap_first h65))

theorem t9530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h86 : W86 m) (h103 : W103 m) (h124 : W124 m) : False :=
  branch8 m
    (fun h48 => ctx.cL716 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 (Seeds.swap_first h48) h65)
    (fun h49 => ctx.cL1 (r459 m) (Seeds.swap_last h49) (Seeds.swap_last h103))
    (fun h50 => ctx.cL1 (r673 m) (Seeds.swap_last h50) (Seeds.swap_last h86))
    (fun h51 => t9514 ctx m h0 h7 h15 h22 h27 h37 h51 h65 h86 h103 h124)
    (fun h52 => ctx.cL329 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) h103 h52)
    (fun h53 => t9529 ctx m h0 h7 h15 h22 h27 h37 h53 h65 h86 h103 h124)

theorem t9531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h86 : W86 m) (h124 : W124 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h103 => t9530 ctx m h0 h7 h15 h22 h27 h37 h65 h86 h103 h124)
    (fun h104 => ctx.cL1 (r681 m) (Seeds.swap_last h86) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL18 (r2290 m) (Seeds.swap_first h27) h106 h22)
    (fun h107 => ctx.cL871 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h22 h65 h107)

theorem t9532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL845 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h22 h65 h85)
    (fun h86 => t9531 ctx m h0 h7 h15 h22 h27 h37 h65 h86 h124)
    (fun h87 => ctx.cL872 (r28 m) (Seeds.swap_last h0) h37 h27 h22 h65 h87)
    (fun h88 => ctx.cL873 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h22 h65 h88)
    (fun h89 => ctx.cL36 (r724 m) (Seeds.swap_first h0) h22 h65 (Seeds.swap_first h89))

theorem t9533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h31 : W31 m) (h38 : W38 m) (h44 : W44 m) (h65 : W65 m) (h75 : W75 m) (h137 : W137 m) : False :=
  branch11 m
    (fun h66 => ctx.cL879 (r1480 m) (Seeds.swap_first h66) h75 (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h22)) (Seeds.swap_last h137) (Seeds.swap_last h31))
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL484 (r126 m) h7 h0 (Seeds.swap_first h65) h68 h44)
    (fun h69 => ctx.cL1 (r1697 m) h69 h75)
    (fun h70 => ctx.cL880 (r27 m) (Seeds.swap_last h0) h31 h38 h15 h22 h70 (Seeds.swap_first h75))
    (fun h71 => ctx.cL881 (r4441 m) (Seeds.swap_first h22) (Seeds.swap_first h38) (Seeds.swap_first h137) h15 h71)

theorem t9534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h44 : W44 m) (h65 : W65 m) (h75 : W75 m) (h124 : W124 m) (h137 : W137 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t9533 ctx m h0 h7 h15 h22 h31 h38 h44 h65 h75 h137)
    (fun h32 => ctx.cL1 (r489 m) h32 h44)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL488 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h44 h124)
    (fun h35 => ctx.cL882 (r722 m) (Seeds.swap_first h0) h15 h7 (Seeds.swap_last h35) h44 h124 h65)

theorem t9535 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h38 : W38 m) (h46 : W46 m) (h53 : W53 m) (h85 : W85 m) (h102 : W102 m) (h163 : W163 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r467 m) (Seeds.swap_last h85) (Seeds.swap_last h114))
    (fun h115 => ctx.cL35 (r2227 m) (Seeds.swap_first h102) (Seeds.swap_first h27) h115 h46)
    (fun h116 => ctx.cL883 (r1147 m) h163 (Seeds.swap_last h27) (Seeds.swap_last h53) (Seeds.swap_last h46) (Seeds.swap_first h38) (Seeds.swap_first h116))
    (fun h117 => ctx.cL884 (r2983 m) (Seeds.swap_last (Seeds.swap_first h85)) h53 h117 (Seeds.swap_last h7) (Seeds.swap_last h46) (Seeds.swap_first h15))
    (fun h118 => ctx.cL1 (r3485 m) h53 h118)
    (fun h119 => ctx.cL20 (r4805 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h119)) (Seeds.swap_last h46))

theorem t9536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h85 : W85 m) (h102 : W102 m) (h124 : W124 m) (h137 : W137 m) (h144 : W144 m) (h163 : W163 m) : False :=
  branch7 m
    (fun h42 => ctx.cL878 (r1347 m) (Seeds.swap_last h22) (Seeds.swap_last h144) (Seeds.swap_last (Seeds.swap_first h53)) h15 (Seeds.swap_first h42) (Seeds.swap_last h85))
    (fun h43 => ctx.cL25 (r1347 m) (Seeds.swap_last h22) (Seeds.swap_last h144) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h7) h43)
    (fun h44 => t9534 ctx m h0 h7 h15 h22 h27 h38 h44 h65 h75 h124 h137)
    (fun h45 => ctx.cL25 (r651 m) (Seeds.swap_last h38) (Seeds.swap_last h102) (Seeds.swap_first h53) (Seeds.swap_first h27) h45)
    (fun h46 => t9535 ctx m h7 h15 h27 h38 h46 h53 h85 h102 h163)
    (fun h47 => ctx.cL34 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h85 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h53))

theorem t9537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h75 : W75 m) (h85 : W85 m) (h102 : W102 m) (h124 : W124 m) (h144 : W144 m) (h163 : W163 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r945 m) (Seeds.swap_last h132) (Seeds.swap_last h144))
    (fun h133 => ctx.cL877 (r1 m) h0 h7 h22 h27 h38 h65 h133)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL1 (r1777 m) (Seeds.swap_last h75) (Seeds.swap_last h135))
    (fun h136 => ctx.cL20 (r3069 m) (Seeds.swap_first h163) (Seeds.swap_first h124) (Seeds.swap_first h136))
    (fun h137 => t9536 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h75 h85 h102 h124 h137 h144 h163)

theorem t9538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h22 : W22 m) (h38 : W38 m) (h65 : W65 m) (h76 : W76 m) (h102 : W102 m) (h111 : W111 m) (h135 : W135 m) (h190 : W190 m) : False :=
  branch11 m
    (fun h66 => ctx.cL886 (r1783 m) (Seeds.swap_last h135) (Seeds.swap_last h76) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_last h111))
    (fun h67 => ctx.cL887 (r1783 m) (Seeds.swap_last h135) (Seeds.swap_last h76) (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h38)))
    (fun h68 => ctx.cL888 (r2531 m) h65 (Seeds.swap_first h102) (Seeds.swap_last h190) (Seeds.swap_last h76) (Seeds.swap_last h68) h111)
    (fun h69 => ctx.cL889 (r853 m) h15 (Seeds.swap_first h0) (Seeds.swap_last h22) h69 h76 (Seeds.swap_first h111))
    (fun h70 => ctx.cL20 (r3981 m) (Seeds.swap_first h111) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h76)))
    (fun h71 => ctx.cL1 (r2651 m) h71 h111)

theorem t9539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h22 : W22 m) (h38 : W38 m) (h65 : W65 m) (h76 : W76 m) (h102 : W102 m) (h135 : W135 m) (h190 : W190 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r353 m) (Seeds.swap_last h102) (Seeds.swap_last h108))
    (fun h109 => ctx.cL885 (r723 m) (Seeds.swap_first h0) h15 h22 h38 h135 h109)
    (fun h110 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h111 => t9538 ctx m h0 h15 h22 h38 h65 h76 h102 h111 h135 h190)
    (fun h112 => ctx.cL544 (r4698 m) (Seeds.swap_first h112) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_last (Seeds.swap_first h76)) (Seeds.swap_last (Seeds.swap_first h135)) (Seeds.swap_last h0) h15)
    (fun h113 => ctx.cL890 (r1783 m) (Seeds.swap_last h135) (Seeds.swap_last h76) (Seeds.swap_first h0) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_last (Seeds.swap_first h113)))

theorem t9540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h65 : W65 m) (h76 : W76 m) (h102 : W102 m) (h124 : W124 m) (h135 : W135 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1785 m) (Seeds.swap_last h135) (Seeds.swap_last h186))
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => ctx.cL1 (r2091 m) (Seeds.swap_last h76) h188)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => t9539 ctx m h0 h15 h22 h38 h65 h76 h102 h135 h190)
    (fun h191 => ctx.cL864 (r1 m) h0 h7 h22 h27 h65 h191)

theorem t9541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h65 : W65 m) (h76 : W76 m) (h102 : W102 m) (h124 : W124 m) (h144 : W144 m) (h163 : W163 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r945 m) (Seeds.swap_last h132) (Seeds.swap_last h144))
    (fun h133 => ctx.cL877 (r1 m) h0 h7 h22 h27 h38 h65 h133)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => t9540 ctx m h0 h7 h15 h22 h27 h38 h65 h76 h102 h124 h135)
    (fun h136 => ctx.cL20 (r3069 m) (Seeds.swap_first h163) (Seeds.swap_first h124) (Seeds.swap_first h136))
    (fun h137 => ctx.cL61 (r4326 m) (Seeds.swap_first h38) (Seeds.swap_first h22) (Seeds.swap_first h76) (Seeds.swap_first h137) h27 h7)

theorem t9542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h85 : W85 m) (h102 : W102 m) (h124 : W124 m) (h144 : W144 m) (h163 : W163 m) : False :=
  branch12 m
    (fun h72 => ctx.cL857 (r1 m) h0 h7 h22 h27 h65 h72)
    (fun h73 => ctx.cL0 (r2205 m) (Seeds.swap_first h73) h65 h85)
    (fun h74 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h75 => t9537 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h75 h85 h102 h124 h144 h163)
    (fun h76 => t9541 ctx m h0 h7 h15 h22 h27 h38 h65 h76 h102 h124 h144 h163)
    (fun h77 => ctx.cL20 (r2925 m) (Seeds.swap_first h85) (Seeds.swap_first h65) (Seeds.swap_first h77))

theorem t9543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h85 : W85 m) (h102 : W102 m) (h124 : W124 m) (h144 : W144 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => t9542 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h85 h102 h124 h144 h163)
    (fun h164 => ctx.cL891 (r1 m) h0 h7 h22 h27 h38 h65 h164)
    (fun h165 => ctx.cL892 (r1 m) h0 h7 h22 h27 h38 h65 h165)
    (fun h166 => ctx.cL893 (r1 m) h0 h7 h22 h27 h38 h65 h166)
    (fun h167 => ctx.cL1 (r3507 m) (Seeds.swap_last h53) h167)

theorem t9544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h85 : W85 m) (h102 : W102 m) (h124 : W124 m) : False :=
  branch24 m
    (fun h144 => t9543 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h85 h102 h124 h144)
    (fun h145 => ctx.cL20 (r1347 m) (Seeds.swap_last h22) (Seeds.swap_last h145) (Seeds.swap_last h85))
    (fun h146 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL20 (r4825 m) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last (Seeds.swap_first h148)) (Seeds.swap_last h7))
    (fun h149 => ctx.cL1 (r3505 m) (Seeds.swap_last h53) h149)

theorem t9545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h85 : W85 m) (h124 : W124 m) : False :=
  branch17 m
    (fun h102 => t9544 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h85 h102 h124)
    (fun h103 => ctx.cL1 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h103))
    (fun h104 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r4803 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h106)) (Seeds.swap_last h27))
    (fun h107 => ctx.cL1 (r3483 m) h53 h107)

theorem t9546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h53 : W53 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t9545 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h85 h124)
    (fun h86 => ctx.cL894 (r1 m) h0 h7 h22 h27 h38 h65 h86)
    (fun h87 => ctx.cL895 (r1 m) h0 h7 h22 h27 h38 h65 h87)
    (fun h88 => ctx.cL896 (r1 m) h0 h7 h22 h27 h38 h65 h88)
    (fun h89 => ctx.cL1 (r3481 m) h53 h89)

theorem t9547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch8 m
    (fun h48 => ctx.cL874 (r110 m) (Seeds.swap_last h48) h38 h22 h27 h7 (Seeds.swap_last h0) (Seeds.swap_first h65))
    (fun h49 => ctx.cL875 (r1 m) h0 h7 h22 h27 h38 h49 h65)
    (fun h50 => ctx.cL1 (r609 m) h38 h50)
    (fun h51 => ctx.cL876 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h22 h51 h65)
    (fun h52 => ctx.cL1 (r1323 m) h22 h52)
    (fun h53 => t9546 ctx m h0 h7 h15 h22 h27 h38 h53 h65 h124)

theorem t9548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h49 : W49 m) (h55 : W55 m) (h88 : W88 m) (h104 : W104 m) (h124 : W124 m) (h163 : W163 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 m h0 h7 h15 h27 h42 h124)
    (fun h43 => ctx.cL1 (r377 m) h43 h49)
    (fun h44 => ctx.cL1 (r497 m) h44 h55)
    (fun h45 => ctx.cL902 (r2902 m) (Seeds.swap_first h49) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h88)) h55 h22 h15)
    (fun h46 => ctx.cL852 (r1147 m) h163 (Seeds.swap_last h27) (Seeds.swap_first h49) (Seeds.swap_last h46) h55 (Seeds.swap_last (Seeds.swap_first h104)))
    (fun h47 => ctx.cL0 (r2903 m) (Seeds.swap_first h49) h47 h55)

theorem t9549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h22 : W22 m) (h41 : W41 m) (h59 : W59 m) (h73 : W73 m) (h104 : W104 m) (h135 : W135 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r347 m) (Seeds.swap_last h73) (Seeds.swap_last h108))
    (fun h109 => ctx.cL904 (r723 m) (Seeds.swap_first h0) h15 h22 (Seeds.swap_last h41) (Seeds.swap_last h59) h135 h109)
    (fun h110 => ctx.cL1 (r665 m) h104 h110)
    (fun h111 => ctx.cL0 (r2765 m) h41 (Seeds.swap_last h111) (Seeds.swap_first h59))
    (fun h112 => ctx.cL1 (r2765 m) h41 h112)
    (fun h113 => ctx.cL1 (r4203 m) h59 h113)

theorem t9550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h73 : W73 m) (h88 : W88 m) (h104 : W104 m) (h124 : W124 m) (h135 : W135 m) (h149 : W149 m) (h163 : W163 m) : False :=
  branch9 m
    (fun h54 => ctx.cL552 (r4855 m) (Seeds.swap_last (Seeds.swap_first h149)) (Seeds.swap_last (Seeds.swap_first h88)) (Seeds.swap_last (Seeds.swap_first h49)) (Seeds.swap_last (Seeds.swap_first h54)) (Seeds.swap_first h15))
    (fun h55 => t9548 ctx m h0 h7 h15 h22 h27 h49 h55 h88 h104 h124 h163)
    (fun h56 => ctx.cL25 (r1013 m) (Seeds.swap_last h27) h163 (Seeds.swap_last h41) (Seeds.swap_first h49) h56)
    (fun h57 => ctx.cL903 (r723 m) (Seeds.swap_first h0) h15 h22 (Seeds.swap_last h41) h57 h135 h73)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => t9549 ctx m h0 h15 h22 h41 h59 h73 h104 h135)

theorem t9551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h73 : W73 m) (h88 : W88 m) (h104 : W104 m) (h124 : W124 m) (h135 : W135 m) (h149 : W149 m) (h190 : W190 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => t9550 ctx m h0 h7 h15 h22 h27 h41 h49 h73 h88 h104 h124 h135 h149 h163)
    (fun h164 => ctx.cL20 (r1013 m) (Seeds.swap_last h27) h164 h104)
    (fun h165 => ctx.cL0 (r1725 m) h135 (Seeds.swap_last h124) h165)
    (fun h166 => ctx.cL1 (r2841 m) (Seeds.swap_last h166) (Seeds.swap_last h190))
    (fun h167 => ctx.cL20 (r1725 m) h135 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h167)))

theorem t9552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h65 : W65 m) (h73 : W73 m) (h88 : W88 m) (h104 : W104 m) (h124 : W124 m) (h149 : W149 m) (h190 : W190 m) : False :=
  branch22 m
    (fun h132 => ctx.cL846 (r1 m) h0 h7 h22 h27 h65 h132)
    (fun h133 => ctx.cL0 (r283 m) h73 (Seeds.swap_last h0) (Seeds.swap_first h133))
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => t9551 ctx m h0 h7 h15 h22 h27 h41 h49 h73 h88 h104 h124 h135 h149 h190)
    (fun h136 => ctx.cL0 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_last h149) h136)
    (fun h137 => ctx.cL20 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_last h149) (Seeds.swap_last h137))

theorem t9553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h65 : W65 m) (h73 : W73 m) (h88 : W88 m) (h124 : W124 m) (h149 : W149 m) (h190 : W190 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r345 m) (Seeds.swap_last h73) (Seeds.swap_last h102))
    (fun h103 => ctx.cL1 (r459 m) (Seeds.swap_last h49) (Seeds.swap_last h103))
    (fun h104 => t9552 ctx m h0 h7 h15 h22 h27 h41 h49 h65 h73 h88 h104 h124 h149 h190)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r2531 m) h65 (Seeds.swap_last h106) (Seeds.swap_last h88))
    (fun h107 => ctx.cL905 (r1 m) h0 h7 h22 h27 h49 h65 h107)

theorem t9554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h49 : W49 m) (h55 : W55 m) (h88 : W88 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 m h0 h7 h15 h27 h42 h124)
    (fun h43 => ctx.cL1 (r377 m) h43 h49)
    (fun h44 => ctx.cL1 (r497 m) h44 h55)
    (fun h45 => ctx.cL902 (r2902 m) (Seeds.swap_first h49) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h88)) h55 h22 h15)
    (fun h46 => ctx.cL906 (r3736 m) (Seeds.swap_first h46) (Seeds.swap_first h55) (Seeds.swap_last h15) h49 h7 (Seeds.swap_first h88))
    (fun h47 => ctx.cL0 (r2903 m) (Seeds.swap_first h49) h47 h55)

theorem t9555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h133 : W133 m) (h149 : W149 m) : False :=
  branch9 m
    (fun h54 => ctx.cL552 (r4855 m) (Seeds.swap_last (Seeds.swap_first h149)) (Seeds.swap_last (Seeds.swap_first h88)) (Seeds.swap_last (Seeds.swap_first h49)) (Seeds.swap_last (Seeds.swap_first h54)) (Seeds.swap_first h15))
    (fun h55 => t9554 ctx m h0 h7 h15 h22 h27 h49 h55 h88 h124)
    (fun h56 => ctx.cL862 (r853 m) h15 (Seeds.swap_first h0) (Seeds.swap_last h22) h133 h56 h75)
    (fun h57 => ctx.cL186 (r723 m) (Seeds.swap_first h0) h15 h22 h57 h133 h75)
    (fun h58 => ctx.cL1 (r1325 m) h22 h58)
    (fun h59 => ctx.cL907 (r723 m) (Seeds.swap_first h0) h15 h22 (Seeds.swap_last h41) (Seeds.swap_last h59) h133 h75)

theorem t9556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h124 : W124 m) (h149 : W149 m) : False :=
  branch22 m
    (fun h132 => ctx.cL846 (r1 m) h0 h7 h22 h27 h65 h132)
    (fun h133 => t9555 ctx m h0 h7 h15 h22 h27 h41 h49 h75 h88 h124 h133 h149)
    (fun h134 => ctx.cL1 (r1345 m) (Seeds.swap_last h22) h134)
    (fun h135 => ctx.cL1 (r1777 m) (Seeds.swap_last h75) (Seeds.swap_last h135))
    (fun h136 => ctx.cL0 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_last h149) h136)
    (fun h137 => ctx.cL20 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_last h149) (Seeds.swap_last h137))

theorem t9557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h65 : W65 m) (h88 : W88 m) (h124 : W124 m) (h149 : W149 m) (h190 : W190 m) : False :=
  branch12 m
    (fun h72 => ctx.cL857 (r1 m) h0 h7 h22 h27 h65 h72)
    (fun h73 => t9553 ctx m h0 h7 h15 h22 h27 h41 h49 h65 h73 h88 h124 h149 h190)
    (fun h74 => ctx.cL0 (r725 m) (Seeds.swap_first h0) h22 h74)
    (fun h75 => t9556 ctx m h0 h7 h15 h22 h27 h41 h49 h65 h75 h88 h124 h149)
    (fun h76 => ctx.cL1 (r2049 m) h76 h88)
    (fun h77 => ctx.cL20 (r4575 m) (Seeds.swap_first h88) (Seeds.swap_last (Seeds.swap_first h77)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t9558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h65 : W65 m) (h88 : W88 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch24 m
    (fun h144 => ctx.cL900 (r1346 m) (Seeds.swap_last h22) (Seeds.swap_last h144) (Seeds.swap_last (Seeds.swap_first h41)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h145 => ctx.cL901 (r1346 m) (Seeds.swap_last h22) (Seeds.swap_last h145) (Seeds.swap_last (Seeds.swap_first h41)) (Seeds.swap_first h7) h27 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h146 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL20 (r379 m) h49 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h148)))
    (fun h149 => t9557 ctx m h0 h7 h15 h22 h27 h41 h49 h65 h88 h124 h149 h190)

theorem t9559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h49 : W49 m) (h65 : W65 m) (h124 : W124 m) (h190 : W190 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r457 m) (Seeds.swap_last h49) (Seeds.swap_last h85))
    (fun h86 => ctx.cL20 (r2573 m) (Seeds.swap_last h65) (Seeds.swap_last h190) (Seeds.swap_last h86))
    (fun h87 => ctx.cL899 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) h7 h49 (Seeds.swap_first h87))
    (fun h88 => t9558 ctx m h0 h7 h15 h22 h27 h41 h49 h65 h88 h124 h190)
    (fun h89 => ctx.cL0 (r2573 m) (Seeds.swap_last h65) (Seeds.swap_last h190) (Seeds.swap_last h89))

theorem t9560 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h50 : W50 m) (h65 : W65 m) (h73 : W73 m) (h80 : W80 m) (h87 : W87 m) (h107 : W107 m) (h139 : W139 m) (h190 : W190 m) : False :=
  branch15 m
    (fun h90 => ctx.cL909 (r4765 m) (Seeds.swap_last (Seeds.swap_first h190)) (Seeds.swap_last (Seeds.swap_first h107)) (Seeds.swap_last (Seeds.swap_first h73)) (Seeds.swap_last (Seeds.swap_first h90)) (Seeds.swap_last h65) (Seeds.swap_last h80))
    (fun h91 => ctx.cL1 (r521 m) h80 h91)
    (fun h92 => ctx.cL601 (r645 m) h92 (Seeds.swap_last h73) h87 (Seeds.swap_first h107) h80 h65)
    (fun h93 => ctx.cL910 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h139 h93 h50)
    (fun h94 => ctx.cL643 (r3141 m) (Seeds.swap_first h87) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h80) (Seeds.swap_last (Seeds.swap_first h190)) h73 h94)
    (fun h95 => ctx.cL20 (r857 m) h15 (Seeds.swap_last h22) (Seeds.swap_last h95))

theorem t9561 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h50 : W50 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h107 : W107 m) (h139 : W139 m) (h151 : W151 m) (h190 : W190 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL20 (r915 m) (Seeds.swap_last h15) h139 h79)
    (fun h80 => t9560 ctx m h7 h15 h22 h50 h65 h73 h80 h87 h107 h139 h190)
    (fun h81 => ctx.cL1 (r1817 m) h81 h87)
    (fun h82 => ctx.cL911 (r917 m) (Seeds.swap_last h15) h151 h139 (Seeds.swap_first h7) h50 h82)
    (fun h83 => ctx.cL912 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h151 (Seeds.swap_last (Seeds.swap_first h83)) h50)

theorem t9562 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h50 : W50 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h107 : W107 m) (h124 : W124 m) (h135 : W135 m) (h148 : W148 m) (h151 : W151 m) (h190 : W190 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r915 m) (Seeds.swap_last h15) (Seeds.swap_last h138))
    (fun h139 => t9561 ctx m h7 h15 h22 h50 h65 h73 h87 h107 h139 h151 h190)
    (fun h140 => ctx.cL1 (r1241 m) h140 h151)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL913 (r1575 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last h22) h142 h50)
    (fun h143 => ctx.cL914 (r2505 m) (Seeds.swap_last (Seeds.swap_first h135)) h190 (Seeds.swap_last h124) h148 h151 (Seeds.swap_last h143))

theorem t9563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h50 : W50 m) (h73 : W73 m) (h107 : W107 m) (h135 : W135 m) (h155 : W155 m) (h168 : W168 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL733 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h41) (Seeds.swap_first h168) (Seeds.swap_last h107) h50)
    (fun h32 => ctx.cL915 (r2396 m) (Seeds.swap_last (Seeds.swap_first h168)) (Seeds.swap_first h135) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h73)) (Seeds.swap_last h22) (Seeds.swap_last h15))
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL916 (r723 m) (Seeds.swap_first h0) h15 h34 (Seeds.swap_last h41) h155 h73)
    (fun h35 => ctx.cL18 (r2668 m) (Seeds.swap_last h35) (Seeds.swap_last h41) h155)

theorem t9564 (ctx : Inputs G) (m : Model G) (h27 : W27 m) (h41 : W41 m) (h50 : W50 m) (h107 : W107 m) (h155 : W155 m) (h163 : W163 m) (h169 : W169 m) : False :=
  branch5 m
    (fun h30 => ctx.cL730 (r969 m) h27 (Seeds.swap_first h30) (Seeds.swap_last h41) h169 h50 (Seeds.swap_last h107))
    (fun h31 => ctx.cL553 (r4813 m) (Seeds.swap_first h107) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_last (Seeds.swap_first h163)) (Seeds.swap_last h169) (Seeds.swap_last (Seeds.swap_first h27)) h31)
    (fun h32 => ctx.cL246 (r1013 m) (Seeds.swap_last h27) h163 (Seeds.swap_last h41) h32 h169 h50)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL1 (r1253 m) (Seeds.swap_last h34) h169)
    (fun h35 => ctx.cL18 (r2668 m) (Seeds.swap_last h35) (Seeds.swap_last h41) h155)

theorem t9565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h50 : W50 m) (h73 : W73 m) (h107 : W107 m) (h124 : W124 m) (h135 : W135 m) (h148 : W148 m) (h155 : W155 m) (h163 : W163 m) (h190 : W190 m) : False :=
  branch28 m
    (fun h168 => t9563 ctx m h0 h15 h22 h27 h41 h50 h73 h107 h135 h155 h168)
    (fun h169 => t9564 ctx m h27 h41 h50 h107 h155 h163 h169)
    (fun h170 => ctx.cL917 (r2505 m) (Seeds.swap_last (Seeds.swap_first h135)) h190 (Seeds.swap_last h124) (Seeds.swap_first h170) h148 (Seeds.swap_last (Seeds.swap_first h155)))
    (fun h171 => ctx.cL20 (r4233 m) h155 (Seeds.swap_last (Seeds.swap_first h171)) (Seeds.swap_last h135))
    (fun h172 => ctx.cL1 (r2789 m) (Seeds.swap_last h41) h172)
    (fun h173 => ctx.cL1 (r4233 m) h155 h173)

theorem t9566 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h50 : W50 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h107 : W107 m) (h124 : W124 m) (h135 : W135 m) (h148 : W148 m) (h163 : W163 m) (h190 : W190 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r917 m) (Seeds.swap_last h15) h150)
    (fun h151 => t9562 ctx m h7 h15 h22 h50 h65 h73 h87 h107 h124 h135 h148 h151 h190)
    (fun h152 => ctx.cL1 (r1349 m) (Seeds.swap_last h22) h152)
    (fun h153 => ctx.cL622 (r853 m) h15 (Seeds.swap_first h0) (Seeds.swap_last h22) h153 h135 (Seeds.swap_last h41))
    (fun h154 => ctx.cL1 (r2081 m) h148 h154)
    (fun h155 => t9565 ctx m h0 h15 h22 h27 h41 h50 h73 h107 h124 h135 h148 h155 h163 h190)

theorem t9567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h50 : W50 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h107 : W107 m) (h124 : W124 m) (h135 : W135 m) (h148 : W148 m) (h190 : W190 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => t9566 ctx m h0 h7 h15 h22 h27 h41 h50 h65 h73 h87 h107 h124 h135 h148 h163 h190)
    (fun h164 => ctx.cL918 (r1 m) h0 h7 h22 h50 h65 h164)
    (fun h165 => ctx.cL0 (r1725 m) h135 (Seeds.swap_last h124) h165)
    (fun h166 => ctx.cL20 (r1835 m) h124 (Seeds.swap_last h148) (Seeds.swap_last h166))
    (fun h167 => ctx.cL20 (r1725 m) h135 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h167)))

theorem t9568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h22 : W22 m) (h27 : W27 m) (h41 : W41 m) (h50 : W50 m) (h65 : W65 m) (h73 : W73 m) (h87 : W87 m) (h107 : W107 m) (h124 : W124 m) (h135 : W135 m) (h190 : W190 m) : False :=
  branch24 m
    (fun h144 => ctx.cL20 (r1627 m) (Seeds.swap_first h144) (Seeds.swap_first h7) (Seeds.swap_first h50))
    (fun h145 => ctx.cL329 (r4443 m) (Seeds.swap_first h22) (Seeds.swap_first h50) (Seeds.swap_last h145) h7)
    (fun h146 => ctx.cL329 (r2505 m) (Seeds.swap_last (Seeds.swap_first h135)) h190 (Seeds.swap_last h124) (Seeds.swap_first h146))
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => t9567 ctx m h0 h7 h15 h22 h27 h41 h50 h65 h73 h87 h107 h124 h135 h148 h190)
    (fun h149 => ctx.cL20 (r4831 m) (Seeds.swap_first h149) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t9506 ctx, t9532 ctx, t9547 ctx, t9559 ctx, t9568 ctx⟩

end SevenDirections.Checked.B122
