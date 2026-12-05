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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 125. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B124

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL35 : ∀ m : Model G, W0 m → W8 m → W128 m → W143 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL253 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W125 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL602 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W184 m → False
  cL664 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W97 m → W120 m → False
  cL364 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W160 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL609 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W123 m → False
  cL614 : ∀ m : Model G, W0 m → W8 m → W29 m → W100 m → W124 m → W182 m → False
  cL405 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W43 m → W82 m → W139 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL338 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W69 m → W130 m → False
  cL480 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W68 m → W120 m → W160 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL967 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W122 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL1011 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W121 m → False
  cL1030 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W122 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL820 : ∀ m : Model G, W0 m → W8 m → W67 m → W123 m → W142 m → False
  cL988 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W47 m → False
  cL985 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W139 m → False
  cL996 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W139 m → False
  cL1020 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W140 m → W180 m → False
  cL1025 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W126 m → W156 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL858 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W67 m → False
  cL734 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W96 m → W131 m → False
  cL872 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W100 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL846 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W126 m → False
  cL731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W130 m → False
  cL864 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W185 m → False
  cL721 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W126 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL995 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W44 m → W65 m → False
  cL897 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W124 m → W180 m → False
  cL898 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W124 m → W182 m → False
  cL839 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W65 m → W124 m → False
  cL908 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W97 m → False
  cL918 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W65 m → W158 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL740 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W130 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL863 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W131 m → W143 m → False
  cL1001 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W156 m → False
  cL953 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W159 m → False
  cL1004 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W138 m → W158 m → False
  cL1006 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W142 m → W158 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL1032 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W101 m → W158 m → False
  cL997 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W142 m → W181 m → False
  cL883 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W159 m → False
  cL1012 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W71 m → W124 m → False
  cL1014 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W185 m → False
  cL979 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W66 m → W160 m → False
  cL991 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W181 m → False
  cL744 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W126 m → W185 m → False
  cL745 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W129 m → W185 m → False
  cL1008 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W130 m → W160 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL852 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W101 m → W125 m → False
  cL1003 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W96 m → W182 m → False
  cL1033 : ∀ m : Model G, W0 m → W7 m → W28 m → W98 m → W125 m → W141 m → False
  cL1019 : ∀ m : Model G, W0 m → W7 m → W29 m → W34 m → W69 m → W160 m → False
  cL1026 : ∀ m : Model G, W0 m → W7 m → W29 m → W35 m → W42 m → W122 m → False
  cL1024 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W120 m → W131 m → False
  cL939 : ∀ m : Model G, W0 m → W7 m → W29 m → W141 m → W156 m → W184 m → False
  cL1010 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W82 m → W161 m → False
  cL855 : ∀ m : Model G, W0 m → W7 m → W43 m → W121 m → W130 m → W139 m → False
  cL1029 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W63 m → W141 m → False
  cL901 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W98 m → W185 m → False
  cL758 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W124 m → False
  cL727 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W65 m → W124 m → False
  cL1007 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W82 m → W139 m → False
  cL1034 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W65 m → W70 m → False
  cL848 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W67 m → W129 m → W138 m → False
  cL992 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W45 m → W65 m → False
  cL993 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W46 m → W124 m → False
  cL871 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W143 m → False
  cL845 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W157 m → False
  cL873 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W124 m → W160 m → False
  cL1017 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W96 m → W124 m → False
  cL874 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W32 m → W42 m → W99 m → False
  cL867 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W47 m → W65 m → W120 m → False
  cL875 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W43 m → W65 m → False
  cL876 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W43 m → W124 m → False
  cL894 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W80 m → False
  cL895 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W81 m → False
  cL896 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W82 m → False
  cL891 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W158 m → False
  cL892 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W159 m → False
  cL893 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W65 m → W160 m → False
  cL905 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W65 m → W101 m → False
  cL919 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W44 m → W65 m → W70 m → False
  cL1015 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W69 m → W98 m → False
  cL1002 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W63 m → False
  cL999 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W80 m → W143 m → False
  cL983 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W81 m → W120 m → False
  cL987 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W63 m → W120 m → False
  cL1000 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W129 m → False
  cL785 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W143 m → False
  cL981 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W130 m → W141 m → False
  cL1022 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W122 m → W130 m → False
  cL865 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W124 m → W139 m → False
  cL766 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W65 m → W124 m → False
  cL1023 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W66 m → W125 m → W127 m → False
  cL1005 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W123 m → W127 m → W141 m → False
  cL994 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W125 m → W127 m → W141 m → False
  cL870 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W125 m → W130 m → W141 m → False
  cL1009 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W71 m → W120 m → W182 m → False
  cL1028 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → W182 m → False
  cL1016 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W160 m → W182 m → False
  cL1013 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W70 m → W124 m → W180 m → False
  cL1031 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W129 m → W140 m → W160 m → False
  cL1027 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W42 m → W122 m → W182 m → False
  cL998 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W127 m → W138 m → False
  ct9645 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W31 m → W45 m → W65 m → W80 m → W97 m → W124 m → False
  ct9652 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W31 m → W47 m → W65 m → W69 m → W80 m → W97 m → W124 m → W127 m → W138 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct9731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W124 m → False
  ct9733 : ∀ m : Model G, W0 m → W7 m → W17 m → W27 m → W31 m → W38 m → W65 m → W72 m → W124 m → W126 m → False
  ct9735 : ∀ m : Model G, W0 m → W7 m → W17 m → W27 m → W31 m → W38 m → W65 m → W69 m → W100 m → W124 m → W126 m → False

theorem t9653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1041 m) (Seeds.swap_last h127) (Seeds.swap_last h156))
    (fun h157 => ctx.cL20 (r315 m) (Seeds.swap_last h31) h97 h157)
    (fun h158 => ctx.cL859 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h158 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h69) h7)
    (fun h159 => ctx.cL20 (r3387 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h160 => ctx.ct9652 m h0 h7 h16 h27 h31 h47 h65 h69 h80 h97 h124 h127 h138 h160)
    (fun h161 => ctx.cL329 (r1623 m) (Seeds.swap_first h138) h124 h127 h161)

theorem t9654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => t9653 ctx m h0 h7 h16 h27 h31 h47 h65 h69 h80 h97 h124 h127 h138)
    (fun h139 => ctx.cL865 m h0 h7 h16 h31 h69 h124 h139)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL20 (r4105 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => ctx.cL1 (r3385 m) (Seeds.swap_last h47) h143)

theorem t9655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => ctx.cL858 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h47) h126)
    (fun h127 => t9654 ctx m h0 h7 h16 h27 h31 h47 h65 h69 h80 h97 h124 h127)
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => ctx.cL329 (r27 m) (Seeds.swap_last h0) h31 h16 (Seeds.swap_first h129))
    (fun h130 => ctx.cL731 m h0 h7 h16 h27 h65 h130)
    (fun h131 => ctx.cL866 (r2694 m) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124) (Seeds.swap_first h7))

theorem t9656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h27 : W27 m) (h38 : W38 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch8 m
    (fun h48 => ctx.cL716 (r1 m) h0 h7 h21 h27 h48 h124)
    (fun h49 => ctx.cL991 (r3385 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h7) (Seeds.swap_first h49) h21)
    (fun h50 => ctx.cL1 (r609 m) h38 h50)
    (fun h51 => ctx.cL992 (r1 m) h0 h7 h21 h27 h38 h51 h65)
    (fun h52 => ctx.cL993 (r1 m) h0 h7 h21 h27 h38 h52 h124)
    (fun h53 => ctx.cL213 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h16) h80 (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last h47))

theorem t9657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h22 : W22 m) (h27 : W27 m) (h38 : W38 m) (h47 : W47 m) (h65 : W65 m) : False :=
  branch8 m
    (fun h48 => ctx.cL874 (r110 m) (Seeds.swap_last h48) h38 h22 h27 h7 (Seeds.swap_last h0) (Seeds.swap_first h65))
    (fun h49 => ctx.cL875 (r1 m) h0 h7 h22 h27 h38 h49 h65)
    (fun h50 => ctx.cL1 (r609 m) h38 h50)
    (fun h51 => ctx.cL876 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h22 h51 h65)
    (fun h52 => ctx.cL1 (r1323 m) h22 h52)
    (fun h53 => ctx.cL35 (r3723 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h47)) h22 (Seeds.swap_last h53))

theorem t9658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h38 : W38 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r601 m) h20 h38)
    (fun h21 => t9656 ctx m h0 h7 h16 h21 h27 h38 h47 h65 h80 h124 h139)
    (fun h22 => t9657 ctx m h0 h7 h16 h22 h27 h38 h47 h65)
    (fun h23 => ctx.cL753 (r3679 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)) h23)

theorem t9659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h47 : W47 m) (h55 : W55 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch8 m
    (fun h48 => ctx.cL716 (r1 m) h0 h7 h21 h27 h48 h124)
    (fun h49 => ctx.cL0 (r2903 m) (Seeds.swap_first h49) h47 h55)
    (fun h50 => ctx.cL870 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h97 (Seeds.swap_last h47) h50 h55)
    (fun h51 => ctx.cL994 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h97 (Seeds.swap_last h47) h51 h55)
    (fun h52 => ctx.cL1 (r1329 m) h40 h52)
    (fun h53 => ctx.cL20 (r3623 m) (Seeds.swap_first h55) (Seeds.swap_first h47) (Seeds.swap_first h53))

theorem t9660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h47 : W47 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch9 m
    (fun h54 => ctx.cL733 (r725 m) (Seeds.swap_first h0) h21 h16 (Seeds.swap_last (Seeds.swap_first h54)) h131 h70)
    (fun h55 => t9659 ctx m h0 h7 h21 h27 h31 h40 h47 h55 h97 h124)
    (fun h56 => ctx.cL995 (r27 m) (Seeds.swap_last h0) h31 h40 h21 h56 h70)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL1 (r1331 m) h40 h58)
    (fun h59 => ctx.cL863 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h16) h80 (Seeds.swap_last (Seeds.swap_first h59)) (Seeds.swap_last h47))

theorem t9661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h21 => t9660 ctx m h0 h7 h16 h21 h27 h31 h40 h47 h70 h80 h97 h124 h131)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL753 (r3679 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)) h23)

theorem t9662 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h47 : W47 m) (h97 : W97 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL745 (r3363 m) h47 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h27) h54 h41)
    (fun h55 => ctx.cL744 (r3363 m) h47 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h27) (Seeds.swap_first h55) h41)
    (fun h56 => ctx.cL0 (r2177 m) (Seeds.swap_first h31) h41 h56)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL243 (r4107 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h58) (Seeds.swap_last h41))
    (fun h59 => ctx.cL20 (r2177 m) (Seeds.swap_first h31) h41 h59)

theorem t9663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h131 : W131 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9658 ctx m h0 h7 h16 h27 h38 h47 h65 h80 h124 h139)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9661 ctx m h0 h7 h16 h27 h31 h40 h47 h65 h70 h80 h97 h124 h131 h139)
    (fun h41 => t9662 ctx m h16 h27 h31 h41 h47 h97 h158)

theorem t9664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h131 : W131 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h158 => t9663 ctx m h0 h7 h16 h27 h31 h47 h65 h70 h80 h97 h124 h131 h139 h158)
    (fun h159 => ctx.cL20 (r3387 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h160 => ctx.cL1 (r2673 m) h131 h160)
    (fun h161 => ctx.cL20 (r3993 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h124))

theorem t9665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => ctx.cL734 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h138 h70)
    (fun h139 => t9664 ctx m h0 h7 h16 h27 h31 h47 h65 h70 h80 h97 h124 h131 h139)
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL20 (r4105 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => ctx.cL20 (r3153 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last h131))

theorem t9666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => ctx.cL858 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h47) h126)
    (fun h127 => ctx.cL867 (r26 m) (Seeds.swap_last h0) h31 h27 h16 (Seeds.swap_first h47) h70 h127)
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => ctx.cL329 (r27 m) (Seeds.swap_last h0) h31 h16 (Seeds.swap_first h129))
    (fun h130 => ctx.cL1 (r1969 m) (Seeds.swap_last h70) (Seeds.swap_last h130))
    (fun h131 => t9665 ctx m h0 h7 h16 h27 h31 h47 h65 h70 h80 h97 h124 h131)

theorem t9667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => ctx.cL857 m h0 h7 h16 h27 h65 h66)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL1 (r513 m) h68 h80)
    (fun h69 => t9655 ctx m h0 h7 h16 h27 h31 h47 h65 h69 h80 h97 h124)
    (fun h70 => t9666 ctx m h0 h7 h16 h27 h31 h47 h65 h70 h80 h97 h124)
    (fun h71 => ctx.cL20 (r3639 m) (Seeds.swap_first h80) (Seeds.swap_first h71) (Seeds.swap_first h65))

theorem t9668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h80 : W80 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_first h42) h65)
    (fun h43 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h44 => ctx.cL1 (r553 m) (Seeds.swap_last h44) (Seeds.swap_last h80))
    (fun h45 => ctx.ct9645 m h0 h7 h16 h27 h31 h45 h65 h80 h97 h124)
    (fun h46 => ctx.cL329 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h97 h46)
    (fun h47 => t9667 ctx m h0 h7 h16 h27 h31 h47 h65 h80 h97 h124)

theorem t9669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => t9668 ctx m h0 h7 h16 h27 h31 h65 h80 h97 h124)
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL18 (r2288 m) (Seeds.swap_first h27) h100 h16)
    (fun h101 => ctx.cL871 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h16 h65 h101)

theorem t9670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL845 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h16 h65 h79)
    (fun h80 => t9669 ctx m h0 h7 h16 h27 h31 h65 h80 h124)
    (fun h81 => ctx.cL872 (r26 m) (Seeds.swap_last h0) h31 h27 h16 h65 h81)
    (fun h82 => ctx.cL873 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h16 h65 h82)
    (fun h83 => ctx.cL36 (r722 m) (Seeds.swap_first h0) h16 h65 (Seeds.swap_first h83))

theorem t9671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h50 : W50 m) (h65 : W65 m) (h96 : W96 m) (h157 : W157 m) (h164 : W164 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r305 m) h96 h102)
    (fun h103 => ctx.cL996 (r1141 m) h157 (Seeds.swap_last h27) (Seeds.swap_last h164) (Seeds.swap_last h47) h50 (Seeds.swap_first h103))
    (fun h104 => ctx.cL1 (r675 m) (Seeds.swap_last h50) (Seeds.swap_last h104))
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r4395 m) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_first h106) h27)
    (fun h107 => ctx.cL997 (r4812 m) (Seeds.swap_first h107) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_last (Seeds.swap_first h164)) (Seeds.swap_first h65) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t9672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h50 : W50 m) (h65 : W65 m) (h96 : W96 m) (h124 : W124 m) (h157 : W157 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => ctx.cL1 (r1145 m) h157 h163)
    (fun h164 => t9671 ctx m h0 h7 h27 h47 h50 h65 h96 h157 h164)
    (fun h165 => ctx.cL883 (r1 m) h0 h7 h27 h50 h65 h165)
    (fun h166 => ctx.cL20 (r2333 m) (Seeds.swap_last (Seeds.swap_first h27)) h166 h50)
    (fun h167 => ctx.cL35 (r1831 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) h167 (Seeds.swap_last h50))

theorem t9673 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h52 : W52 m) (h79 : W79 m) (h86 : W86 m) (h157 : W157 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r443 m) (Seeds.swap_last h79) h114)
    (fun h115 => ctx.cL883 (r1141 m) h157 (Seeds.swap_last h27) (Seeds.swap_last h47) (Seeds.swap_last h52) (Seeds.swap_first h32) (Seeds.swap_first h115))
    (fun h116 => ctx.cL1 (r683 m) (Seeds.swap_last h86) h116)
    (fun h117 => ctx.cL1 (r3365 m) h47 h117)
    (fun h118 => ctx.cL988 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h86) h47 h118 h52)
    (fun h119 => ctx.cL20 (r4085 m) (Seeds.swap_first h47) (Seeds.swap_last h119) (Seeds.swap_last h52))

theorem t9674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h52 : W52 m) (h65 : W65 m) (h79 : W79 m) (h157 : W157 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r401 m) h79 h85)
    (fun h86 => t9673 ctx m h7 h27 h32 h47 h52 h79 h86 h157)
    (fun h87 => ctx.cL34 (r1818 m) h87 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last (Seeds.swap_first h52)) (Seeds.swap_last h27))
    (fun h88 => ctx.cL20 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h88 h52)
    (fun h89 => ctx.cL35 (r2527 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) h89 (Seeds.swap_last h52))

theorem t9675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h53 : W53 m) (h157 : W157 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL34 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) (Seeds.swap_last h32) h157 (Seeds.swap_first h53) h47)
    (fun h38 => ctx.cL35 (r3609 m) (Seeds.swap_first h32) (Seeds.swap_first h47) h38 h53)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL988 (r1 m) h0 h7 h20 h27 h40 h53)
    (fun h41 => ctx.cL20 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_last h41) (Seeds.swap_last h53))

theorem t9676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h53 : W53 m) (h79 : W79 m) (h157 : W157 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t9675 ctx m h0 h7 h20 h27 h32 h47 h53 h157)
    (fun h21 => ctx.cL34 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h16) h79 (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_last h47))
    (fun h22 => ctx.cL35 (r3723 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h47)) h22 (Seeds.swap_last h53))
    (fun h23 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t9677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL25 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7) h49)
    (fun h50 => t9672 ctx m h0 h7 h27 h47 h50 h65 h96 h124 h157)
    (fun h51 => ctx.cL25 (r531 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_first h47) (Seeds.swap_first h27) h51)
    (fun h52 => t9674 ctx m h0 h7 h27 h32 h47 h52 h65 h79 h157)
    (fun h53 => t9676 ctx m h0 h7 h16 h27 h32 h47 h53 h79 h157)

theorem t9678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => t9677 ctx m h0 h7 h16 h27 h32 h47 h65 h79 h96 h124 h138 h157)
    (fun h158 => ctx.cL891 m h0 h7 h16 h27 h32 h65 h158)
    (fun h159 => ctx.cL892 m h0 h7 h16 h27 h32 h65 h159)
    (fun h160 => ctx.cL893 m h0 h7 h16 h27 h32 h65 h160)
    (fun h161 => ctx.cL1 (r3387 m) (Seeds.swap_last h47) h161)

theorem t9679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t9678 ctx m h0 h7 h16 h27 h32 h47 h65 h79 h96 h124 h138)
    (fun h139 => ctx.cL20 (r1227 m) (Seeds.swap_last h16) (Seeds.swap_last h139) (Seeds.swap_last h79))
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL20 (r4105 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => ctx.cL1 (r3385 m) (Seeds.swap_last h47) h143)

theorem t9680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => t9679 ctx m h0 h7 h16 h27 h32 h47 h65 h79 h96 h124)
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1 (r531 m) (Seeds.swap_last h32) h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r4083 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h101 => ctx.cL1 (r3363 m) h47 h101)

theorem t9681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t9680 ctx m h0 h7 h16 h27 h32 h47 h65 h79 h124)
    (fun h80 => ctx.cL894 m h0 h7 h16 h27 h32 h65 h80)
    (fun h81 => ctx.cL895 m h0 h7 h16 h27 h32 h65 h81)
    (fun h82 => ctx.cL896 m h0 h7 h16 h27 h32 h65 h82)
    (fun h83 => ctx.cL1 (r3361 m) h47 h83)

theorem t9682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => ctx.cL874 (r86 m) (Seeds.swap_last h42) h32 h16 h27 h7 (Seeds.swap_last h0) (Seeds.swap_first h65))
    (fun h43 => ctx.cL875 m h0 h7 h16 h27 h32 h43 h65)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => ctx.cL876 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 h16 h45 h65)
    (fun h46 => ctx.cL1 (r1203 m) h16 h46)
    (fun h47 => t9681 ctx m h0 h7 h16 h27 h32 h47 h65 h124)

theorem t9683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h103 : W103 m) (h110 : W110 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1 (r465 m) (Seeds.swap_last h85) (Seeds.swap_last h103))
    (fun h86 => ctx.cL979 (r471 m) (Seeds.swap_last h103) (Seeds.swap_last h86) (Seeds.swap_first h65) h82 h110 (Seeds.swap_last h184))
    (fun h87 => ctx.cL25 (r321 m) (Seeds.swap_last h67) h98 h65 (Seeds.swap_first h82) h87)
    (fun h88 => ctx.cL998 (r2949 m) (Seeds.swap_first h103) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h88)) (Seeds.swap_last h82) (Seeds.swap_last h184) h110 h67)
    (fun h89 => ctx.cL338 (r3250 m) (Seeds.swap_first h65) (Seeds.swap_first h103) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) h89 (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t9684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h110 : W110 m) (h124 : W124 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch17 m
    (fun h102 => ctx.cL721 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_last h110) (Seeds.swap_last h43) (Seeds.swap_first h27) h102)
    (fun h103 => t9683 ctx m h0 h7 h27 h65 h67 h82 h98 h103 h110 h124 h184)
    (fun h104 => ctx.cL1 (r665 m) h104 h110)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL740 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_last h110) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h27) h106)
    (fun h107 => ctx.cL614 (r3915 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) (Seeds.swap_last h67) (Seeds.swap_last h110) (Seeds.swap_last (Seeds.swap_first h65)) h107)

theorem t9685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h75 : W75 m) (h98 : W98 m) (h102 : W102 m) (h112 : W112 m) (h124 : W124 m) (h157 : W157 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1000 (r3963 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h112) (Seeds.swap_last h157) (Seeds.swap_last h43) (Seeds.swap_first h27) h36)
    (fun h37 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h38 => ctx.cL525 (r4698 m) (Seeds.swap_first h112) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_last (Seeds.swap_first h75)) h35 (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL99 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 h124 h65 (Seeds.swap_first h75))
    (fun h41 => ctx.cL1001 (r2269 m) (Seeds.swap_last (Seeds.swap_first h102)) h41 (Seeds.swap_first h27) h98 h35 h43)

theorem t9686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h102 : W102 m) (h112 : W112 m) (h124 : W124 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch12 m
    (fun h72 => ctx.cL999 (r2229 m) (Seeds.swap_first h102) h65 h98 h72 (Seeds.swap_first h67) (Seeds.swap_last h184) h82)
    (fun h73 => ctx.cL1 (r281 m) h67 h73)
    (fun h74 => ctx.cL985 (r2228 m) (Seeds.swap_first h102) h65 (Seeds.swap_first h27) (Seeds.swap_last h74) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h75 => t9685 ctx m h0 h7 h16 h27 h35 h43 h65 h75 h98 h102 h112 h124 h157)
    (fun h76 => ctx.cL1002 (r321 m) (Seeds.swap_last h67) h98 h112 h65 h76 h102 (Seeds.swap_first h82))
    (fun h77 => ctx.cL1 (r2771 m) h77 h112)

theorem t9687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h112 : W112 m) (h124 : W124 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch17 m
    (fun h102 => t9686 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h98 h102 h112 h124 h157 h184)
    (fun h103 => ctx.cL781 (r3963 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h112) (Seeds.swap_last h157) (Seeds.swap_first h27) h103)
    (fun h104 => ctx.cL987 (r321 m) (Seeds.swap_last h67) h98 h112 h65 h104 (Seeds.swap_first h82) h184)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL1 (r2777 m) h106 h112)
    (fun h107 => ctx.cL785 (r3963 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h112) (Seeds.swap_last h157) (Seeds.swap_last h43) (Seeds.swap_first h27) (Seeds.swap_last h107))

theorem t9688 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h52 : W52 m) (h82 : W82 m) (h98 : W98 m) (h117 : W117 m) (h157 : W157 m) : False :=
  branch9 m
    (fun h54 => ctx.cL981 (r811 m) (Seeds.swap_first h54) h16 h43 h52 h7 (Seeds.swap_first h117) (Seeds.swap_first h82))
    (fun h55 => ctx.cL25 (r1011 m) (Seeds.swap_last h27) h157 (Seeds.swap_last h35) (Seeds.swap_first h43) h55)
    (fun h56 => ctx.cL852 (r1141 m) h157 (Seeds.swap_last h27) (Seeds.swap_first h43) (Seeds.swap_last h52) h56 (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h57 => ctx.cL20 (r1337 m) h52 (Seeds.swap_last h57) (Seeds.swap_last h117))
    (fun h58 => ctx.cL1 (r1337 m) h52 h58)
    (fun h59 => ctx.cL35 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) h52 (Seeds.swap_last h59))

theorem t9689 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h113 : W113 m) (h117 : W117 m) (h124 : W124 m) (h157 : W157 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL281 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h35) h113 (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h50))
    (fun h51 => ctx.cL18 (r3022 m) (Seeds.swap_first h51) h117 h16)
    (fun h52 => t9688 ctx m h7 h16 h27 h35 h43 h52 h82 h98 h117 h157)
    (fun h53 => ctx.cL280 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h98) h53 h113)

theorem t9690 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h113 : W113 m) (h124 : W124 m) (h157 : W157 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r437 m) (Seeds.swap_last h43) h114)
    (fun h115 => ctx.cL1 (r569 m) (Seeds.swap_last h98) h115)
    (fun h116 => ctx.cL758 (r565 m) (Seeds.swap_last h98) (Seeds.swap_last h43) (Seeds.swap_last h116) (Seeds.swap_first h35) h113 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h117 => t9689 ctx m h7 h16 h27 h35 h43 h65 h82 h98 h113 h117 h124 h157)
    (fun h118 => ctx.cL727 (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h35) h113 (Seeds.swap_last h43) (Seeds.swap_last h118) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h27))
    (fun h119 => ctx.cL1 (r4217 m) h113 h119)

theorem t9691 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r323 m) (Seeds.swap_last h67) h108)
    (fun h109 => ctx.cL1 (r545 m) h98 h109)
    (fun h110 => t9684 ctx m h0 h7 h27 h35 h43 h65 h67 h82 h98 h110 h124 h157 h184)
    (fun h111 => ctx.cL1 (r2645 m) h35 h111)
    (fun h112 => t9687 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h98 h112 h124 h157 h184)
    (fun h113 => t9690 ctx m h7 h16 h27 h35 h43 h65 h82 h98 h113 h124 h157)

theorem t9692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h129 : W129 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => t9691 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h98 h124 h157 h184)
    (fun h158 => ctx.cL20 (r1011 m) (Seeds.swap_last h27) h158 h98)
    (fun h159 => ctx.cL0 (r1719 m) h129 (Seeds.swap_last h124) h159)
    (fun h160 => ctx.cL1 (r2721 m) (Seeds.swap_last h160) (Seeds.swap_last h184))
    (fun h161 => ctx.cL20 (r1719 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t9693 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL846 m h0 h7 h16 h27 h65 h126)
    (fun h127 => ctx.cL0 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h127))
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => t9692 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h98 h124 h129 h184)
    (fun h130 => ctx.cL0 (r3153 m) (Seeds.swap_first h124) (Seeds.swap_last h143) h130)
    (fun h131 => ctx.cL20 (r3153 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last h131))

theorem t9694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h124 : W124 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h98 => t9693 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h98 h124 h143 h184)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r2529 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => ctx.cL905 m h0 h7 h16 h27 h43 h65 h101)

theorem t9695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h43 : W43 m) (h50 : W50 m) (h58 : W58 m) (h143 : W143 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r603 m) h20 h50)
    (fun h21 => ctx.cL1005 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h143) h50 h58 h43)
    (fun h22 => ctx.cL1 (r1325 m) h22 h58)
    (fun h23 => ctx.cL0 (r1451 m) (Seeds.swap_first h7) h23 h50)

theorem t9696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h50 : W50 m) (h82 : W82 m) (h96 : W96 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch9 m
    (fun h54 => ctx.cL953 (r118 m) (Seeds.swap_last h54) h50 h43 h7 (Seeds.swap_first h82) (Seeds.swap_first h143))
    (fun h55 => ctx.cL1004 (r2245 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h27) (Seeds.swap_first h158) h55 (Seeds.swap_last h50))
    (fun h56 => ctx.cL1 (r617 m) h50 h56)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => t9695 ctx m h0 h7 h16 h43 h50 h58 h143)
    (fun h59 => ctx.cL1006 (r2245 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h27) (Seeds.swap_first h158) h59 (Seeds.swap_last h50))

theorem t9697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h51 : W51 m) (h96 : W96 m) (h104 : W104 m) (h158 : W158 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1007 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) h35 h104 (Seeds.swap_first h96) h158 h43)
    (fun h38 => ctx.cL1 (r651 m) (Seeds.swap_last h38) h104)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL1008 (r3987 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h43) (Seeds.swap_last h40) h104)
    (fun h41 => ctx.cL863 (r3023 m) (Seeds.swap_first h51) (Seeds.swap_first h43) (Seeds.swap_last h27) h96 (Seeds.swap_last (Seeds.swap_first h41)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t9698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h38 : W38 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h127 : W127 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r601 m) h20 h38)
    (fun h21 => ctx.cL992 (r1 m) h0 h7 h21 h27 h38 h51 h65)
    (fun h22 => ctx.cL1009 (r2665 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h38) (Seeds.swap_first h16) h22)
    (fun h23 => ctx.cL973 (r3721 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h69) (Seeds.swap_last h23) h38)

theorem t9699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h107 : W107 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL939 (r3781 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h37) h51 (Seeds.swap_last h107))
    (fun h38 => t9698 ctx m h0 h7 h16 h27 h35 h38 h51 h65 h69 h127)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL20 (r971 m) h27 (Seeds.swap_last h40) (Seeds.swap_last h107))
    (fun h41 => ctx.cL863 (r3023 m) (Seeds.swap_first h51) (Seeds.swap_first h43) (Seeds.swap_last h27) h96 (Seeds.swap_last (Seeds.swap_first h41)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t9700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h96 : W96 m) (h127 : W127 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r305 m) h96 h102)
    (fun h103 => ctx.cL253 (r2223 m) (Seeds.swap_first h96) h65 h103 (Seeds.swap_first h69) (Seeds.swap_last h184) (Seeds.swap_first h82))
    (fun h104 => t9697 ctx m h0 h27 h35 h43 h51 h96 h104 h158)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r1101 m) h51 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h106)))
    (fun h107 => t9699 ctx m h0 h7 h16 h27 h35 h43 h51 h65 h69 h96 h107 h127 h158)

theorem t9701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h52 : W52 m) (h65 : W65 m) (h127 : W127 m) (h186 : W186 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1010 (r2572 m) (Seeds.swap_last h65) (Seeds.swap_first h186) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h0) (Seeds.swap_first h132) (Seeds.swap_last (Seeds.swap_first h52)))
    (fun h133 => ctx.cL1 (r1001 m) h127 h133)
    (fun h134 => ctx.cL1011 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h134) h52 h65)
    (fun h135 => ctx.cL1 (r1785 m) (Seeds.swap_last h135) (Seeds.swap_last h186))
    (fun h136 => ctx.cL1012 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h52 h136 h65)
    (fun h137 => ctx.cL1013 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h52 h137 h65 (Seeds.swap_first h186))

theorem t9702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h52 : W52 m) (h65 : W65 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch31 m
    (fun h186 => t9701 ctx m h0 h7 h27 h52 h65 h127 h186)
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => ctx.cL753 (r4113 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h127) (Seeds.swap_last h188))
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL18 (r1012 m) (Seeds.swap_last h27) (Seeds.swap_last h52) (Seeds.swap_last h190))
    (fun h191 => ctx.cL1014 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h52 h65 (Seeds.swap_last h191))

theorem t9703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => t9696 ctx m h0 h7 h16 h27 h35 h43 h50 h82 h96 h143 h158)
    (fun h51 => t9700 ctx m h0 h7 h16 h27 h35 h43 h51 h65 h69 h82 h96 h127 h158 h184)
    (fun h52 => t9702 ctx m h0 h7 h27 h52 h65 h124 h127 h143 h158 h184)
    (fun h53 => ctx.cL753 (r2245 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h27) (Seeds.swap_first h158) h53)

theorem t9704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h96 : W96 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1041 m) (Seeds.swap_last h127) (Seeds.swap_last h156))
    (fun h157 => ctx.cL1003 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_first h43) h7 h16 (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h158 => t9703 ctx m h0 h7 h16 h27 h35 h43 h65 h69 h82 h96 h124 h127 h143 h158 h184)
    (fun h159 => ctx.cL20 (r2667 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43))
    (fun h160 => ctx.cL1 (r2721 m) (Seeds.swap_last h160) (Seeds.swap_last h184))
    (fun h161 => ctx.cL1 (r3393 m) h143 h161)

theorem t9705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h96 : W96 m) (h124 : W124 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL846 m h0 h7 h16 h27 h65 h126)
    (fun h127 => t9704 ctx m h0 h7 h16 h27 h35 h43 h65 h69 h82 h96 h124 h127 h143 h184)
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => ctx.cL1 (r1753 m) (Seeds.swap_last h69) (Seeds.swap_last h129))
    (fun h130 => ctx.cL0 (r3153 m) (Seeds.swap_first h124) (Seeds.swap_last h143) h130)
    (fun h131 => ctx.cL20 (r3153 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last h131))

theorem t9706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => t9705 ctx m h0 h7 h16 h27 h35 h43 h65 h69 h82 h96 h124 h143 h184)
    (fun h97 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1015 m h0 h7 h16 h27 h65 h69 h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r2529 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => ctx.cL905 m h0 h7 h16 h27 h43 h65 h101)

theorem t9707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h124 : W124 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL857 m h0 h7 h16 h27 h65 h66)
    (fun h67 => t9694 ctx m h0 h7 h16 h27 h35 h43 h65 h67 h82 h124 h143 h184)
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => t9706 ctx m h0 h7 h16 h27 h35 h43 h65 h69 h82 h124 h143 h184)
    (fun h70 => ctx.cL1 (r1929 m) h70 h82)
    (fun h71 => ctx.cL20 (r3855 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t9708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL900 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h139 => ctx.cL901 (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h7) h27 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h140 => ctx.cL1 (r1227 m) (Seeds.swap_last h16) h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL20 (r373 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t9707 ctx m h0 h7 h16 h27 h35 h43 h65 h82 h124 h143 h184)

theorem t9709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => ctx.cL899 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h7 h43 (Seeds.swap_first h81))
    (fun h82 => t9708 ctx m h0 h7 h16 h27 h35 h43 h65 h82 h124 h184)
    (fun h83 => ctx.cL0 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h83))

theorem t9710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h23 : W23 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h144 : W144 m) (h152 : W152 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1017 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 (Seeds.swap_last h23) h144 h65)
    (fun h38 => ctx.cL855 (r4482 m) (Seeds.swap_first h152) (Seeds.swap_last (Seeds.swap_first h23)) (Seeds.swap_first h38) (Seeds.swap_last h16) h129 (Seeds.swap_first h0))
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL727 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 (Seeds.swap_last h23) h124 h65)
    (fun h41 => ctx.cL36 (r3721 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h23) (Seeds.swap_last h41))

theorem t9711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h144 : W144 m) (h152 : W152 m) : False :=
  branch3 m
    (fun h18 => ctx.cL422 (r21 m) h18 h7 h16 h44 h81 (Seeds.swap_last h144))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1016 (r2641 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_last h152) h20)
    (fun h21 => ctx.cL1 (r939 m) (Seeds.swap_last h21) (Seeds.swap_last h144))
    (fun h22 => ctx.cL1 (r1349 m) (Seeds.swap_last h22) h152)
    (fun h23 => t9710 ctx m h0 h7 h16 h23 h27 h35 h65 h124 h129 h144 h152)

theorem t9712 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h144 : W144 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r953 m) (Seeds.swap_last h144) (Seeds.swap_last h150))
    (fun h151 => ctx.cL478 (r1629 m) (Seeds.swap_first h144) h124 h142 h151 h129 h184 h157)
    (fun h152 => t9711 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h124 h129 h144 h152)
    (fun h153 => ctx.cL1 (r1961 m) h142 h153)
    (fun h154 => ctx.cL309 (r1673 m) (Seeds.swap_last (Seeds.swap_first h144)) h154 h142 h129 (Seeds.swap_first h184) (Seeds.swap_last h157))
    (fun h155 => ctx.cL481 (r1629 m) (Seeds.swap_first h144) h124 h142 (Seeds.swap_last (Seeds.swap_first h155)) h129 h184 h157)

theorem t9713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h20 : W20 m) (h35 : W35 m) (h44 : W44 m) (h67 : W67 m) (h81 : W81 m) (h132 : W132 m) (h145 : W145 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1018 (r1204 m) h16 (Seeds.swap_first h54) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0) (Seeds.swap_last h132) (Seeds.swap_last h67))
    (fun h55 => ctx.cL1 (r497 m) h44 h55)
    (fun h56 => ctx.cL1 (r605 m) h20 h56)
    (fun h57 => ctx.cL1 (r1205 m) h16 h57)
    (fun h58 => ctx.cL1019 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h20) (Seeds.swap_first h145) h58)
    (fun h59 => ctx.cL1020 (r3613 m) (Seeds.swap_first h44) (Seeds.swap_first h16) h59 (Seeds.swap_last (Seeds.swap_first h81)) h20 h145)

theorem t9714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h132 : W132 m) (h145 : W145 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t9713 ctx m h0 h7 h16 h20 h35 h44 h67 h81 h132 h145)
    (fun h21 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h22 => ctx.cL953 (r943 m) (Seeds.swap_last h132) (Seeds.swap_last h22) (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_last h35) (Seeds.swap_first h67))
    (fun h23 => ctx.cL1000 (r127 m) h7 h0 h23 (Seeds.swap_first h65) h27 h124 h145)

theorem t9715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h35 : W35 m) (h124 : W124 m) (h129 : W129 m) (h134 : W134 m) (h142 : W142 m) (h145 : W145 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch25 m
    (fun h150 => ctx.cL405 (r1655 m) (Seeds.swap_first h150) h142 h129 h134 h124 (Seeds.swap_first h184) (Seeds.swap_last h157))
    (fun h151 => ctx.cL1021 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) (Seeds.swap_last h134) (Seeds.swap_first h151) h145)
    (fun h152 => ctx.cL1 (r1355 m) h134 h152)
    (fun h153 => ctx.cL1 (r1961 m) h142 h153)
    (fun h154 => ctx.cL625 (r4604 m) (Seeds.swap_first h154) (Seeds.swap_first h134) h129 (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h155 => ctx.cL609 (r1959 m) h142 (Seeds.swap_last h129) (Seeds.swap_last h155) h124 h134 (Seeds.swap_last h157))

theorem t9716 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h137 : W137 m) (h142 : W142 m) (h145 : W145 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch33 m
    (fun h198 => ctx.cL1 (r1877 m) (Seeds.swap_last h81) h198)
    (fun h199 => ctx.cL1 (r2003 m) (Seeds.swap_last h142) h199)
    (fun h200 => ctx.cL1023 (r3155 m) (Seeds.swap_first h124) (Seeds.swap_first h145) (Seeds.swap_last h142) h200 (Seeds.swap_first h157) (Seeds.swap_last h137) h129)
    (fun h201 => ctx.cL18 (r3046 m) (Seeds.swap_first h145) h201 (Seeds.swap_last h16))
    (fun h202 => ctx.cL1024 (r2703 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h157) (Seeds.swap_last h137) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h202))
    (fun h203 => ctx.cL18 (r4025 m) (Seeds.swap_first h184) h203 (Seeds.swap_last h137))

theorem t9717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h145 : W145 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch22 m
    (fun h132 => t9714 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h124 h132 h145)
    (fun h133 => ctx.cL18 (r1004 m) h133 h145 (Seeds.swap_last h65))
    (fun h134 => t9715 ctx m h0 h16 h35 h124 h129 h134 h142 h145 h157 h184)
    (fun h135 => ctx.cL1 (r1721 m) h129 h135)
    (fun h136 => ctx.cL1022 (r3154 m) (Seeds.swap_first h124) (Seeds.swap_first h145) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h27) h136 (Seeds.swap_first h0))
    (fun h137 => t9716 ctx m h16 h81 h124 h129 h137 h142 h145 h157 h184)

theorem t9718 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h67 : W67 m) (h91 : W91 m) (h101 : W101 m) (h116 : W116 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h146 : W146 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1025 (r2668 m) (Seeds.swap_last h35) (Seeds.swap_first h168) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h91)))
    (fun h169 => ctx.cL278 (r3675 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h101) (Seeds.swap_last h116) (Seeds.swap_first h35) (Seeds.swap_first h169) h27)
    (fun h170 => ctx.cL602 (r1011 m) (Seeds.swap_last h27) h157 (Seeds.swap_last h35) h170 h44 h116)
    (fun h171 => ctx.cL1 (r2669 m) (Seeds.swap_last h35) h171)
    (fun h172 => ctx.cL480 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) h157 (Seeds.swap_last h172) h142 h146)
    (fun h173 => ctx.cL364 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) (Seeds.swap_last h173) h142 h146)

theorem t9719 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h91 : W91 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h146 : W146 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch19 m
    (fun h114 => ctx.cL848 (r3377 m) h101 (Seeds.swap_first h114) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h65) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h91)))
    (fun h115 => ctx.cL1 (r587 m) (Seeds.swap_last h91) (Seeds.swap_last h115))
    (fun h116 => t9718 ctx m h16 h27 h35 h44 h67 h91 h101 h116 h124 h129 h142 h146 h157 h184)
    (fun h117 => ctx.cL1 (r3377 m) h101 h117)
    (fun h118 => ctx.cL1026 (r3613 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h118) (Seeds.swap_first h91) h7)
    (fun h119 => ctx.cL1027 (r3613 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h119 (Seeds.swap_first h91) h7 (Seeds.swap_last h146))

theorem t9720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h67 : W67 m) (h81 : W81 m) (h93 : W93 m) (h129 : W129 m) (h146 : W146 m) : False :=
  branch3 m
    (fun h18 => ctx.cL165 (r3613 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h18 (Seeds.swap_last h146))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1028 (r2641 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h93) h20)
    (fun h21 => ctx.cL0 (r863 m) h21 (Seeds.swap_last h16) h93)
    (fun h22 => ctx.cL20 (r3859 m) (Seeds.swap_first h93) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h22)))
    (fun h23 => ctx.cL1029 (r723 m) (Seeds.swap_first h0) h16 (Seeds.swap_last h23) (Seeds.swap_last h35) h129 h93)

theorem t9721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h146 : W146 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch15 m
    (fun h90 => ctx.cL25 (r4155 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h67)) h90)
    (fun h91 => t9719 ctx m h7 h16 h27 h35 h44 h65 h67 h81 h91 h101 h124 h129 h142 h146 h157 h184)
    (fun h92 => ctx.cL179 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h92 h146 (Seeds.swap_last h44))
    (fun h93 => t9720 ctx m h0 h7 h16 h35 h44 h67 h81 h93 h129 h146)
    (fun h94 => ctx.cL1030 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h94 h146 (Seeds.swap_last h44))
    (fun h95 => ctx.cL18 (r3749 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h95) h146)

theorem t9722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch24 m
    (fun h144 => t9712 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h124 h129 h142 h144 h157 h184)
    (fun h145 => t9717 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h124 h129 h142 h145 h157 h184)
    (fun h146 => t9721 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h101 h124 h129 h142 h146 h157 h184)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL967 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h148) (Seeds.swap_last h44))
    (fun h149 => ctx.cL68 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) h157 h142 (Seeds.swap_last h149))

theorem t9723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => t9722 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h101 h124 h129 h142 h157 h184)
    (fun h158 => ctx.cL918 m h0 h7 h16 h44 h65 h158)
    (fun h159 => ctx.cL0 (r1719 m) h129 (Seeds.swap_last h124) h159)
    (fun h160 => ctx.cL20 (r1833 m) h124 (Seeds.swap_last h142) (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r1719 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t9724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1621 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL329 (r3723 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h139) h7)
    (fun h140 => ctx.cL329 (r2481 m) (Seeds.swap_last (Seeds.swap_first h129)) h184 (Seeds.swap_last h124) (Seeds.swap_first h140))
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => t9723 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h101 h124 h129 h142 h184)
    (fun h143 => ctx.cL20 (r4111 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t9725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL846 m h0 h7 h16 h27 h65 h126)
    (fun h127 => ctx.cL0 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h127))
    (fun h128 => ctx.cL1 (r1225 m) (Seeds.swap_last h16) h128)
    (fun h129 => t9724 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h101 h124 h129 h184)
    (fun h130 => ctx.cL18 (r128 m) h7 h44 h130)
    (fun h131 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)

theorem t9726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL908 m h0 h7 h16 h44 h65 h97)
    (fun h98 => ctx.cL1 (r555 m) (Seeds.swap_last h44) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1 (r2715 m) (Seeds.swap_last h100) (Seeds.swap_last h184))
    (fun h101 => t9725 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h101 h124 h184)

theorem t9727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL0 (r2199 m) (Seeds.swap_first h67) h65 h79)
    (fun h80 => ctx.cL20 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => t9726 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h81 h124 h184)
    (fun h82 => ctx.cL0 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last h44))
    (fun h83 => ctx.cL20 (r2199 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem t9728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL857 m h0 h7 h16 h27 h65 h66)
    (fun h67 => t9727 ctx m h0 h7 h16 h27 h35 h44 h65 h67 h124 h184)
    (fun h68 => ctx.cL0 (r723 m) (Seeds.swap_first h0) h16 h68)
    (fun h69 => ctx.cL820 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h69) (Seeds.swap_last h7) (Seeds.swap_last h44))
    (fun h70 => ctx.cL919 m h0 h7 h16 h27 h44 h65 h70)
    (fun h71 => ctx.cL1 (r2691 m) (Seeds.swap_last h71) h184)

theorem t9729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL839 m h0 h7 h16 h42 h65 h124)
    (fun h43 => t9709 ctx m h0 h7 h16 h27 h35 h43 h65 h124 h184)
    (fun h44 => t9728 ctx m h0 h7 h16 h27 h35 h44 h65 h124 h184)
    (fun h45 => ctx.cL766 m h0 h7 h16 h35 h45 h65 h124)
    (fun h46 => ctx.cL0 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) h46)
    (fun h47 => ctx.cL20 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t9730 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => ctx.cL897 m h0 h7 h16 h35 h124 h180)
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => ctx.cL898 m h0 h7 h16 h35 h124 h182)
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => t9729 ctx m h0 h7 h16 h27 h35 h65 h124 h184)
    (fun h185 => ctx.cL864 m h0 h7 h16 h27 h65 h185)

theorem t9731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t9670 ctx m h0 h7 h16 h27 h31 h65 h124)
    (fun h32 => t9682 ctx m h0 h7 h16 h27 h32 h65 h124)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL1 (r1201 m) h16 h34)
    (fun h35 => t9730 ctx m h0 h7 h16 h27 h35 h65 h124)

theorem t9732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h65 : W65 m) (h72 : W72 m) (h126 : W126 m) (h135 : W135 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r601 m) h20 h38)
    (fun h21 => ctx.cL983 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h135 h126 h31 (Seeds.swap_last (Seeds.swap_first h72)))
    (fun h22 => ctx.cL857 (r1 m) h0 h7 h22 h27 h65 h72)
    (fun h23 => ctx.cL664 (r1543 m) (Seeds.swap_last (Seeds.swap_first h72)) h23 h0 h17 (Seeds.swap_first h126) (Seeds.swap_last h38))

theorem t9733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h65 : W65 m) (h72 : W72 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r881 m) h126 h132)
    (fun h133 => ctx.cL857 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h124 h133)
    (fun h134 => ctx.cL0 (r29 m) (Seeds.swap_last h0) h38 (Seeds.swap_last h134))
    (fun h135 => t9732 ctx m h0 h7 h17 h27 h31 h38 h65 h72 h126 h135)
    (fun h136 => ctx.cL20 (r29 m) (Seeds.swap_last h0) h38 h136)
    (fun h137 => ctx.cL1031 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h72) (Seeds.swap_last h137) (Seeds.swap_last h38))

theorem t9734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h69 : W69 m) (h76 : W76 m) (h100 : W100 m) (h126 : W126 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1032 (r116 m) (Seeds.swap_last h54) h38 h31 (Seeds.swap_first h76) (Seeds.swap_first h69) (Seeds.swap_last h126))
    (fun h55 => ctx.cL1033 (r1639 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h76) (Seeds.swap_first h31) (Seeds.swap_first h55))
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL18 (r2289 m) (Seeds.swap_first h27) h100 h57)
    (fun h58 => ctx.cL1034 (r253 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h38) (Seeds.swap_first h69) h76 (Seeds.swap_first h17) h58)
    (fun h59 => ctx.cL18 (r3844 m) (Seeds.swap_first h17) h59 h76)

theorem t9735 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h65 : W65 m) (h69 : W69 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch12 m
    (fun h72 => t9733 ctx m h0 h7 h17 h27 h31 h38 h65 h72 h124 h126)
    (fun h73 => ctx.cL721 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => t9734 ctx m h0 h17 h27 h31 h38 h69 h76 h100 h126)
    (fun h77 => ctx.cL731 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h124 h77)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t9731 ctx, t9733 ctx, t9735 ctx⟩

end SevenDirections.Checked.B124
