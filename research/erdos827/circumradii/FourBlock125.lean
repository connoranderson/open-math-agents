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

/-! Conditional deductions for the seven-point chord proof, block 126. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B125

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL253 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W61 m → W125 m → False
  cL309 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W101 m → W156 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL484 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W68 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL538 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W79 m → W185 m → False
  cL681 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W158 m → False
  cL680 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W156 m → False
  cL334 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W181 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL422 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W81 m → W120 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL602 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W184 m → False
  cL364 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W160 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL601 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W67 m → W83 m → False
  cL614 : ∀ m : Model G, W0 m → W8 m → W29 m → W100 m → W124 m → W182 m → False
  cL478 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W83 m → W138 m → False
  cL481 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W43 m → W83 m → W138 m → False
  cL378 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W121 m → W129 m → False
  cL450 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W121 m → W131 m → False
  cL536 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W33 m → W64 m → W121 m → False
  cL338 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W62 m → W69 m → W130 m → False
  cL480 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W68 m → W120 m → W160 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL967 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W122 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL1030 : ∀ m : Model G, W0 m → W7 m → W44 m → W71 m → W122 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL1055 : ∀ m : Model G, W0 m → W7 m → W47 m → W123 m → W128 m → False
  cL1049 : ∀ m : Model G, W0 m → W7 m → W122 m → W128 m → W180 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL1046 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W67 m → False
  cL827 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W99 m → False
  cL921 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W82 m → W141 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL1025 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W126 m → W156 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL1048 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W44 m → W67 m → False
  cL858 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W67 m → False
  cL731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W130 m → False
  cL721 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W126 m → False
  cL805 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W126 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL977 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W160 m → False
  cL978 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W83 m → W121 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL897 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W124 m → W180 m → False
  cL898 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W124 m → W182 m → False
  cL839 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W65 m → W124 m → False
  cL1054 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W99 m → W138 m → False
  cL925 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W67 m → W79 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL740 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W130 m → False
  cL1050 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W97 m → W124 m → False
  cL863 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W131 m → W143 m → False
  cL1001 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W156 m → False
  cL953 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W159 m → False
  cL1040 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W139 m → W183 m → False
  cL1035 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W101 m → W156 m → False
  cL1004 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W138 m → W158 m → False
  cL1006 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W142 m → W158 m → False
  cL976 : ∀ m : Model G, W0 m → W7 m → W26 m → W139 m → W161 m → W180 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL926 : ∀ m : Model G, W0 m → W7 m → W27 m → W43 m → W129 m → W140 m → False
  cL1042 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → W185 m → False
  cL1012 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W71 m → W124 m → False
  cL1041 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W97 m → W181 m → False
  cL1044 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W128 m → W138 m → False
  cL1008 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W130 m → W160 m → False
  cL961 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W141 m → W159 m → False
  cL852 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W101 m → W125 m → False
  cL774 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → W184 m → False
  cL780 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W125 m → W184 m → False
  cL940 : ∀ m : Model G, W0 m → W7 m → W28 m → W97 m → W158 m → W185 m → False
  cL1033 : ∀ m : Model G, W0 m → W7 m → W28 m → W98 m → W125 m → W141 m → False
  cL1037 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W184 m → False
  cL1036 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W143 m → W184 m → False
  cL798 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W143 m → W182 m → False
  cL1024 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W120 m → W131 m → False
  cL939 : ∀ m : Model G, W0 m → W7 m → W29 m → W141 m → W156 m → W184 m → False
  cL974 : ∀ m : Model G, W0 m → W7 m → W35 m → W44 m → W66 m → W124 m → False
  cL855 : ∀ m : Model G, W0 m → W7 m → W43 m → W121 m → W130 m → W139 m → False
  cL1039 : ∀ m : Model G, W0 m → W7 m → W43 m → W122 m → W129 m → W140 m → False
  cL1052 : ∀ m : Model G, W0 m → W7 m → W122 m → W127 m → W142 m → W180 m → False
  cL901 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W98 m → W185 m → False
  cL758 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W124 m → False
  cL727 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W65 m → W124 m → False
  cL1007 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W82 m → W139 m → False
  cL1043 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W98 m → W120 m → False
  cL1034 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W65 m → W70 m → False
  cL848 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W67 m → W129 m → W138 m → False
  cL941 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W130 m → W139 m → W159 m → False
  cL938 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W43 m → W101 m → False
  cL931 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W43 m → W139 m → False
  cL924 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W45 m → W143 m → False
  cL920 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W65 m → W97 m → False
  cL1017 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W35 m → W96 m → W124 m → False
  cL882 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W45 m → W70 m → W131 m → False
  cL932 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W61 m → W124 m → False
  cL1038 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W82 m → False
  cL1002 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W42 m → W63 m → False
  cL999 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W80 m → W143 m → False
  cL942 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W143 m → W159 m → False
  cL987 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W63 m → W120 m → False
  cL840 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W65 m → W124 m → False
  cL975 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W31 m → W64 m → W143 m → False
  cL943 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W69 m → W141 m → False
  cL1000 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W129 m → False
  cL785 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W143 m → False
  cL981 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W45 m → W130 m → W141 m → False
  cL1022 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W69 m → W122 m → W130 m → False
  cL960 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W45 m → W64 m → W69 m → False
  cL1057 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W82 m → W101 m → W139 m → False
  cL1023 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W66 m → W125 m → W127 m → False
  cL937 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W64 m → W69 m → W158 m → False
  cL1005 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W123 m → W127 m → W141 m → False
  cL1045 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W82 m → W121 m → W139 m → False
  cL1059 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W68 m → W121 m → W139 m → False
  cL1009 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W71 m → W120 m → W182 m → False
  cL1056 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W71 m → W121 m → W139 m → False
  cL1016 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W160 m → W182 m → False
  cL1051 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W66 m → W159 m → False
  cL1053 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W65 m → W70 m → W120 m → False
  cL1027 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W42 m → W122 m → W182 m → False
  cL998 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W127 m → W138 m → False
  ct9463 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → False
  ct9631 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W65 m → W124 m → False
  ct9731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W124 m → False
  ct9733 : ∀ m : Model G, W0 m → W7 m → W17 m → W27 m → W31 m → W38 m → W65 m → W72 m → W124 m → W126 m → False
  ct9735 : ∀ m : Model G, W0 m → W7 m → W17 m → W27 m → W31 m → W38 m → W65 m → W69 m → W100 m → W124 m → W126 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  ct9816 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W47 m → W69 m → W79 m → W98 m → W125 m → W130 m → False

theorem t9736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h40 : W40 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h145 : W145 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h21 => ctx.cL921 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h17) h145 h80 h43)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL1035 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_first h17) h23 (Seeds.swap_first h145))

theorem t9737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h40 : W40 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h166 : W166 m) (h182 : W182 m) : False :=
  branch24 m
    (fun h144 => ctx.cL970 (r127 m) h7 h0 (Seeds.swap_first h65) h40 (Seeds.swap_first h144))
    (fun h145 => t9736 ctx m h0 h7 h17 h27 h40 h43 h65 h80 h124 h145)
    (fun h146 => ctx.cL1036 (r3927 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h124) h146 (Seeds.swap_last h166))
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL20 (r1835 m) h124 (Seeds.swap_last h148) (Seeds.swap_last h166))
    (fun h149 => ctx.cL1037 (r3927 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h124) (Seeds.swap_last h149) (Seeds.swap_last h166))

theorem t9738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h40 : W40 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => ctx.cL774 (r3175 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h163) (Seeds.swap_first h0) (Seeds.swap_last h40))
    (fun h164 => ctx.cL1 (r1371 m) (Seeds.swap_last h40) h164)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => t9737 ctx m h0 h7 h17 h27 h40 h43 h65 h80 h124 h126 h143 h166 h182)
    (fun h167 => ctx.cL780 (r3175 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h167) (Seeds.swap_first h0) (Seeds.swap_last h40))

theorem t9739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch12 m
    (fun h72 => ctx.cL781 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h65 h72)
    (fun h73 => ctx.cL839 (r253 m) h31 (Seeds.swap_last h0) h41 h73 (Seeds.swap_first h17) h126)
    (fun h74 => ctx.cL840 (r253 m) h31 (Seeds.swap_last h0) h41 (Seeds.swap_first h69) (Seeds.swap_last h74) (Seeds.swap_first h17) h126)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL785 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h7 h65 (Seeds.swap_last h76))
    (fun h77 => ctx.cL1 (r2761 m) h41 h77)

theorem t9740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.ct9735 m h0 h7 h17 h27 h31 h38 h65 h69 h100 h124 h126)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9738 ctx m h0 h7 h17 h27 h40 h43 h65 h80 h124 h126 h143 h159 h182)
    (fun h41 => t9739 ctx m h0 h7 h17 h27 h31 h41 h65 h69 h124 h126)

theorem t9741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1755 m) (Seeds.swap_last h69) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => t9740 ctx m h0 h7 h17 h27 h31 h43 h65 h69 h80 h100 h124 h126 h143 h159 h182)
    (fun h183 => ctx.cL1 (r2601 m) (Seeds.swap_last h159) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r2571 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h185 => ctx.cL1 (r3417 m) (Seeds.swap_last h143) h185)

theorem t9742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL0 (r1599 m) (Seeds.swap_first h126) h124 h157)
    (fun h158 => ctx.cL329 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h158 h43)
    (fun h159 => t9741 ctx m h0 h7 h17 h27 h31 h43 h65 h69 h80 h100 h124 h126 h143 h159)
    (fun h160 => ctx.cL20 (r2677 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h161 => ctx.cL20 (r1599 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h161))

theorem t9743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => ctx.cL920 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h17) h124 h139)
    (fun h140 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => t9742 ctx m h0 h7 h17 h27 h31 h43 h65 h69 h80 h100 h124 h126 h143)

theorem t9744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h98 => ctx.cL1 (r561 m) (Seeds.swap_last h80) (Seeds.swap_last h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => t9743 ctx m h0 h7 h17 h27 h31 h43 h65 h69 h80 h100 h124 h126)
    (fun h101 => ctx.cL924 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h17) h43 h101)

theorem t9745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h79))
    (fun h80 => t9744 ctx m h0 h7 h17 h27 h31 h43 h65 h69 h80 h124 h126)
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t9746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => ctx.cL0 (r157 m) h66 h0 (Seeds.swap_first h126))
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r877 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t9745 ctx m h0 h7 h17 h27 h31 h43 h65 h69 h124 h126)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => ctx.cL925 (r126 m) h7 h0 h17 h71 h43 h31)

theorem t9747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h45 : W45 m) (h69 : W69 m) (h76 : W76 m) (h79 : W79 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch9 m
    (fun h54 => ctx.cL927 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h160 (Seeds.swap_last h101) (Seeds.swap_first h54))
    (fun h55 => ctx.cL1033 (r1639 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_last h76) (Seeds.swap_first h31) (Seeds.swap_first h55))
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL25 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h45) h57)
    (fun h58 => ctx.cL1034 (r253 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h38) (Seeds.swap_first h69) h76 (Seeds.swap_first h17) h58)
    (fun h59 => ctx.cL18 (r3844 m) (Seeds.swap_first h17) h59 h76)

theorem t9748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch12 m
    (fun h72 => ctx.ct9733 m h0 h7 h17 h27 h31 h38 h65 h72 h124 h126)
    (fun h73 => ctx.cL721 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => t9747 ctx m h0 h7 h17 h27 h31 h38 h45 h69 h76 h79 h101 h126 h160)
    (fun h77 => ctx.cL731 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h124 h77)

theorem t9749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h45 : W45 m) (h65 : W65 m) (h101 : W101 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL378 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h160 (Seeds.swap_last h101) h45 h49)
    (fun h50 => ctx.cL488 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 h50 h124)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL1 (r1329 m) h40 h52)
    (fun h53 => ctx.cL450 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h160 (Seeds.swap_last h101) h45 (Seeds.swap_last h53))

theorem t9750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9748 ctx m h0 h7 h17 h27 h31 h38 h45 h65 h69 h79 h101 h124 h126 h160)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9749 ctx m h0 h7 h27 h31 h40 h45 h65 h101 h124 h160)
    (fun h41 => t9739 ctx m h0 h7 h17 h27 h31 h41 h65 h69 h124 h126)

theorem t9751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL926 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h45 (Seeds.swap_first h69) h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r1095 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t9750 ctx m h0 h7 h17 h27 h31 h45 h65 h69 h79 h101 h124 h126 h160)

theorem t9752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t9751 ctx m h0 h7 h17 h27 h31 h45 h65 h69 h79 h124 h126 h160)
    (fun h80 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t9753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h45 : W45 m) (h71 : W71 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r317 m) (Seeds.swap_last h31) h108)
    (fun h109 => ctx.cL1 (r545 m) h98 h109)
    (fun h110 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h111 => ctx.cL1 (r2651 m) h71 h111)
    (fun h112 => ctx.cL932 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last h38) h98 h112 h160 h45)
    (fun h113 => ctx.cL727 (r253 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h38) h71 h113 (Seeds.swap_first h17) h126)

theorem t9754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h65 : W65 m) (h71 : W71 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h21 => ctx.cL536 (r27 m) (Seeds.swap_last h0) h31 h40 h17 h21 h71 h126)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL727 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 (Seeds.swap_last h23) h124 h65)

theorem t9755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h71 : W71 m) (h75 : W75 m) (h124 : W124 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL727 (r1 m) h0 h7 h20 h27 h41 h65 h124)
    (fun h21 => ctx.cL20 (r2761 m) h41 (Seeds.swap_last (Seeds.swap_first h75)) (Seeds.swap_last h21))
    (fun h22 => ctx.cL1038 (r253 m) h31 (Seeds.swap_last h0) h41 h71 (Seeds.swap_first h75) (Seeds.swap_first h17) h22)
    (fun h23 => ctx.cL36 (r2176 m) (Seeds.swap_first h31) h41 (Seeds.swap_first h17) (Seeds.swap_first h23))

theorem t9756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h71 : W71 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) (h180 : W180 m) : False :=
  branch12 m
    (fun h72 => ctx.cL781 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h65 h72)
    (fun h73 => ctx.cL839 (r253 m) h31 (Seeds.swap_last h0) h41 h73 (Seeds.swap_first h17) h126)
    (fun h74 => ctx.cL798 (r3175 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) h74 (Seeds.swap_last h41))
    (fun h75 => t9755 ctx m h0 h7 h17 h27 h31 h41 h65 h71 h75 h124)
    (fun h76 => ctx.cL785 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h7 h65 (Seeds.swap_last h76))
    (fun h77 => ctx.cL28 (r2485 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h71) (Seeds.swap_last h65) (Seeds.swap_last h77) (Seeds.swap_first h98))

theorem t9757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h71 : W71 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9753 ctx m h0 h17 h27 h31 h38 h45 h71 h98 h126 h160)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9754 ctx m h0 h7 h17 h27 h31 h40 h65 h71 h124 h126)
    (fun h41 => t9756 ctx m h0 h7 h17 h27 h31 h41 h65 h71 h98 h124 h126 h180)

theorem t9758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h71 : W71 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t9757 ctx m h0 h7 h17 h27 h31 h45 h65 h71 h98 h124 h126 h160 h180)
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => ctx.cL937 (r126 m) h7 h0 h17 h71 h27 h45 (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => ctx.cL329 (r921 m) (Seeds.swap_last h126) h140 h124 (Seeds.swap_first h184))
    (fun h185 => ctx.cL0 (r3291 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last h71))

theorem t9759 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h71 : W71 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL931 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h17) h45 h97)
    (fun h98 => t9758 ctx m h0 h7 h17 h27 h31 h45 h65 h71 h98 h124 h126 h140 h160)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL1 (r2649 m) h71 h100)
    (fun h101 => ctx.cL0 (r3249 m) (Seeds.swap_first h65) (Seeds.swap_last h101) h71)

theorem t9760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL0 (r157 m) h66 h0 (Seeds.swap_first h126))
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL20 (r877 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t9752 ctx m h0 h7 h17 h27 h31 h45 h65 h69 h124 h126 h140 h160)
    (fun h70 => ctx.cL1 (r1921 m) h17 h70)
    (fun h71 => t9759 ctx m h0 h7 h17 h27 h31 h45 h65 h71 h124 h126 h140 h160)

theorem t9761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL0 (r1599 m) (Seeds.swap_first h126) h124 h157)
    (fun h158 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h159 => ctx.cL20 (r3075 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) h31)
    (fun h160 => t9760 ctx m h0 h7 h17 h27 h31 h45 h65 h124 h126 h140 h160)
    (fun h161 => ctx.cL20 (r1599 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h161))

theorem t9762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => t9761 ctx m h0 h7 h17 h27 h31 h45 h65 h124 h126 h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL1 (r1947 m) (Seeds.swap_last h17) h142)
    (fun h143 => ctx.cL938 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h17) h45 h143)

theorem t9763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_first h42) h65)
    (fun h43 => t9746 ctx m h0 h7 h17 h27 h31 h43 h65 h124 h126)
    (fun h44 => ctx.cL0 (r1449 m) (Seeds.swap_first h7) h17 h44)
    (fun h45 => t9762 ctx m h0 h7 h17 h27 h31 h45 h65 h124 h126)
    (fun h46 => ctx.cL882 (r26 m) (Seeds.swap_last h0) h31 h27 h17 h46 h65 h124)
    (fun h47 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t9764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => t9763 ctx m h0 h7 h17 h27 h31 h65 h124 h126)
    (fun h127 => ctx.cL617 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h31 h127)
    (fun h128 => ctx.cL939 (r3750 m) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h7) h27 (Seeds.swap_last h65))
    (fun h129 => ctx.cL20 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last h31))
    (fun h130 => ctx.cL1 (r1945 m) (Seeds.swap_last h17) h130)
    (fun h131 => ctx.cL785 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h27 h124 (Seeds.swap_last h131))

theorem t9765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h45 : W45 m) (h49 : W49 m) (h80 : W80 m) (h138 : W138 m) (h146 : W146 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1008 (r3843 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h45) (Seeds.swap_last h20) h146)
    (fun h21 => ctx.cL1007 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h17) h146 (Seeds.swap_first h138) h80 h45)
    (fun h22 => ctx.cL1 (r1347 m) (Seeds.swap_last h22) h146)
    (fun h23 => ctx.cL863 (r2902 m) (Seeds.swap_first h49) (Seeds.swap_first h45) (Seeds.swap_last h7) h138 (Seeds.swap_first h23) (Seeds.swap_first h17))

theorem t9766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h22 : W22 m) (h27 : W27 m) (h32 : W32 m) (h49 : W49 m) (h65 : W65 m) (h66 : W66 m) (h129 : W129 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1039 (r2180 m) (Seeds.swap_first h37) (Seeds.swap_first h27) h65 h49 h22 h7)
    (fun h38 => ctx.cL1009 (r1921 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h129) h0 (Seeds.swap_last h22) (Seeds.swap_first h32) h38)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL1 (r1321 m) h22 h40)
    (fun h41 => ctx.cL973 (r3607 m) (Seeds.swap_first h32) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h129)) h41 h22)

theorem t9767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h49 : W49 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h129 : W129 m) (h138 : W138 m) (h149 : W149 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))
    (fun h21 => ctx.cL939 (r3637 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h21) h49 (Seeds.swap_last h149))
    (fun h22 => t9766 ctx m h0 h7 h17 h22 h27 h32 h49 h65 h66 h129)
    (fun h23 => ctx.cL863 (r2902 m) (Seeds.swap_first h49) (Seeds.swap_first h45) (Seeds.swap_last h7) h138 (Seeds.swap_first h23) (Seeds.swap_first h17))

theorem t9768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h49 : W49 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r905 m) h138 h144)
    (fun h145 => ctx.cL253 (r1623 m) (Seeds.swap_first h138) h124 h145 h129 (Seeds.swap_last h182) (Seeds.swap_first h160))
    (fun h146 => t9765 ctx m h0 h7 h17 h45 h49 h80 h138 h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL20 (r379 m) h49 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h148)))
    (fun h149 => t9767 ctx m h0 h7 h17 h27 h32 h45 h49 h65 h66 h80 h129 h138 h149)

theorem t9769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h50 : W50 m) (h65 : W65 m) (h66 : W66 m) (h124 : W124 m) (h186 : W186 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1 (r161 m) h66 h72)
    (fun h73 => ctx.cL1040 (r2466 m) (Seeds.swap_first h186) (Seeds.swap_last h65) (Seeds.swap_first h73) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h50)))
    (fun h74 => ctx.cL484 (r127 m) h7 h0 (Seeds.swap_first h65) h74 h50)
    (fun h75 => ctx.cL1 (r1779 m) (Seeds.swap_last h75) (Seeds.swap_last h186))
    (fun h76 => ctx.cL1041 (r1788 m) (Seeds.swap_last h186) (Seeds.swap_last h76) (Seeds.swap_last h65) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h50)))
    (fun h77 => ctx.cL1012 (r1 m) h0 h7 h27 h50 h77 h124)

theorem t9770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h50 : W50 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch31 m
    (fun h186 => t9769 ctx m h0 h7 h27 h50 h65 h66 h124 h186)
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => ctx.cL18 (r172 m) (Seeds.swap_last h7) (Seeds.swap_last h50) (Seeds.swap_last h188))
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => ctx.cL753 (r4095 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h66) (Seeds.swap_last h190))
    (fun h191 => ctx.cL1042 (r1 m) h0 h7 h27 h50 h65 h191)

theorem t9771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h52 : W52 m) (h56 : W56 m) (h101 : W101 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1005 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_last h101) h52 h56 h45)
    (fun h38 => ctx.cL1 (r611 m) h38 h56)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL1 (r1329 m) h40 h52)
    (fun h41 => ctx.cL0 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_last h41) h52)

theorem t9772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h52 : W52 m) (h80 : W80 m) (h101 : W101 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch9 m
    (fun h54 => ctx.cL953 (r839 m) (Seeds.swap_last (Seeds.swap_first h54)) h52 h45 h27 (Seeds.swap_first h160) (Seeds.swap_first h101))
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => t9771 ctx m h0 h27 h32 h45 h52 h56 h101)
    (fun h57 => ctx.cL1004 (r1645 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h80) h57 (Seeds.swap_last h52))
    (fun h58 => ctx.cL1 (r1337 m) h52 h58)
    (fun h59 => ctx.cL1006 (r1645 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h80) (Seeds.swap_last h59) (Seeds.swap_last h52))

theorem t9773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => t9768 ctx m h0 h7 h17 h27 h32 h45 h49 h65 h66 h80 h124 h129 h138 h160 h182)
    (fun h50 => t9770 ctx m h0 h7 h27 h50 h65 h66 h80 h101 h124 h182)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => t9772 ctx m h0 h7 h17 h27 h32 h45 h52 h80 h101 h138 h160)
    (fun h53 => ctx.cL753 (r1645 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h80) (Seeds.swap_last h53))

theorem t9774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => t9773 ctx m h0 h7 h17 h27 h32 h45 h65 h66 h80 h101 h124 h129 h138 h160 h182)
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => ctx.cL20 (r171 m) (Seeds.swap_last h7) h80 h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL20 (r1833 m) h124 (Seeds.swap_last h142) (Seeds.swap_last h160))
    (fun h143 => ctx.cL510 (r3072 m) (Seeds.swap_last (Seeds.swap_first h45)) h143 (Seeds.swap_last h27) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h0))

theorem t9775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h101 : W101 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL0 (r157 m) h66 h0 (Seeds.swap_first h126))
    (fun h127 => ctx.cL943 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h27 h45 h127)
    (fun h128 => ctx.cL0 (r27 m) (Seeds.swap_last h0) h32 (Seeds.swap_last h128))
    (fun h129 => t9774 ctx m h0 h7 h17 h27 h32 h45 h65 h66 h80 h101 h124 h129 h160 h182)
    (fun h130 => ctx.cL20 (r3999 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t9776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h101 : W101 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL942 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h79 h0 (Seeds.swap_first h7) h45 (Seeds.swap_first h27))
    (fun h80 => t9775 ctx m h0 h7 h17 h27 h32 h45 h65 h66 h80 h101 h124 h160 h182)
    (fun h81 => ctx.cL20 (r1923 m) h17 (Seeds.swap_last h81) (Seeds.swap_last h45))
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => ctx.cL1 (r3369 m) h83 h101)

theorem t9777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h145 : W145 m) (h152 : W152 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => ctx.cL1 (r1185 m) (Seeds.swap_last h145) (Seeds.swap_last h163))
    (fun h164 => ctx.cL1043 (r921 m) (Seeds.swap_last h126) h140 h152 h124 h145 h164 h182)
    (fun h165 => ctx.cL827 (r921 m) (Seeds.swap_last h126) h140 h152 h124 h145 h165)
    (fun h166 => ctx.cL998 (r3045 m) (Seeds.swap_first h145) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h166)) (Seeds.swap_last h160) (Seeds.swap_last h182) h152 h126)
    (fun h167 => ctx.cL338 (r3154 m) (Seeds.swap_first h124) (Seeds.swap_first h145) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h167 (Seeds.swap_last h27) (Seeds.swap_first h0))

theorem t9778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h152 : W152 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch24 m
    (fun h144 => ctx.cL721 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h152) (Seeds.swap_last h45) (Seeds.swap_first h7) h144)
    (fun h145 => t9777 ctx m h0 h7 h27 h65 h124 h126 h140 h145 h152 h160 h182)
    (fun h146 => ctx.cL1 (r1361 m) h146 h152)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL740 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h152) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7) h148)
    (fun h149 => ctx.cL614 (r4041 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) (Seeds.swap_last h126) (Seeds.swap_last h152) (Seeds.swap_last (Seeds.swap_first h124)) h149)

theorem t9779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h135 : W135 m) (h140 : W140 m) (h144 : W144 m) (h154 : W154 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1000 (r3867 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last h154) (Seeds.swap_last h79) (Seeds.swap_last h45) (Seeds.swap_first h7) (Seeds.swap_first h18))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL99 (r1 m) h0 h7 h20 h27 h65 h124 h135)
    (fun h21 => ctx.cL1 (r939 m) (Seeds.swap_last h21) (Seeds.swap_last h144))
    (fun h22 => ctx.cL525 (r4602 m) (Seeds.swap_first h154) (Seeds.swap_last (Seeds.swap_first h22)) (Seeds.swap_last h135) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_first h32))
    (fun h23 => ctx.cL1001 (r1669 m) (Seeds.swap_last (Seeds.swap_first h144)) (Seeds.swap_last h23) (Seeds.swap_first h7) h140 (Seeds.swap_last h17) h45)

theorem t9780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h144 : W144 m) (h154 : W154 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r881 m) h126 h132)
    (fun h133 => ctx.cL999 (r1629 m) (Seeds.swap_first h144) h124 h140 h133 (Seeds.swap_first h126) (Seeds.swap_last h182) h160)
    (fun h134 => ctx.cL1044 (r1 m) h0 h7 h27 h65 h134 h144)
    (fun h135 => t9779 ctx m h0 h7 h17 h27 h32 h45 h65 h79 h124 h135 h140 h144 h154)
    (fun h136 => ctx.cL1 (r2075 m) h136 h154)
    (fun h137 => ctx.cL1002 (r921 m) (Seeds.swap_last h126) h140 h154 h124 h137 h144 (Seeds.swap_first h160))

theorem t9781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h154 : W154 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch24 m
    (fun h144 => t9780 ctx m h0 h7 h17 h27 h32 h45 h65 h79 h124 h126 h140 h144 h154 h160 h182)
    (fun h145 => ctx.cL781 (r3867 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last h154) (Seeds.swap_last h79) (Seeds.swap_first h7) h145)
    (fun h146 => ctx.cL987 (r921 m) (Seeds.swap_last h126) h140 h154 h124 h146 (Seeds.swap_first h160) h182)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL1 (r2081 m) h148 h154)
    (fun h149 => ctx.cL785 (r3867 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last h154) (Seeds.swap_last h79) (Seeds.swap_last h45) (Seeds.swap_first h7) (Seeds.swap_last h149))

theorem t9782 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h50 : W50 m) (h79 : W79 m) (h140 : W140 m) (h160 : W160 m) (h177 : W177 m) : False :=
  branch9 m
    (fun h54 => ctx.cL981 (r93 m) h54 h32 h45 h50 h27 (Seeds.swap_first h177) (Seeds.swap_first h160))
    (fun h55 => ctx.cL1 (r491 m) h32 h55)
    (fun h56 => ctx.cL1 (r617 m) h50 h56)
    (fun h57 => ctx.cL25 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h45) h57)
    (fun h58 => ctx.cL852 (r397 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) (Seeds.swap_last h50) h58 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h59 => ctx.cL1045 (r3403 m) h177 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h50)) (Seeds.swap_last h27) (Seeds.swap_last h59) (Seeds.swap_first h32))

theorem t9783 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h140 : W140 m) (h155 : W155 m) (h160 : W160 m) (h177 : W177 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL18 (r2903 m) (Seeds.swap_first h49) h177 h32)
    (fun h50 => t9782 ctx m h7 h17 h27 h32 h45 h50 h79 h140 h160 h177)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL281 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) h155 (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h52))
    (fun h53 => ctx.cL280 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h140) (Seeds.swap_last h53) h155)

theorem t9784 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h140 : W140 m) (h155 : W155 m) (h160 : W160 m) : False :=
  branch29 m
    (fun h174 => ctx.cL1 (r1157 m) (Seeds.swap_last h45) h174)
    (fun h175 => ctx.cL1 (r1283 m) (Seeds.swap_last h140) h175)
    (fun h176 => ctx.cL758 (r1279 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_last h176) (Seeds.swap_last (Seeds.swap_first h17)) h155 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h177 => t9783 ctx m h7 h17 h27 h32 h45 h65 h79 h124 h140 h155 h160 h177)
    (fun h178 => ctx.cL727 (r3757 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) h155 (Seeds.swap_last h45) (Seeds.swap_last h178) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))
    (fun h179 => ctx.cL1 (r4235 m) h155 h179)

theorem t9785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r923 m) (Seeds.swap_last h126) h150)
    (fun h151 => ctx.cL1 (r1241 m) h140 h151)
    (fun h152 => t9778 ctx m h0 h7 h17 h27 h45 h65 h79 h124 h126 h140 h152 h160 h182)
    (fun h153 => ctx.cL1 (r1949 m) (Seeds.swap_last h17) h153)
    (fun h154 => t9781 ctx m h0 h7 h17 h27 h32 h45 h65 h79 h124 h126 h140 h154 h160 h182)
    (fun h155 => t9784 ctx m h7 h17 h27 h32 h45 h65 h79 h124 h140 h155 h160)

theorem t9786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => t9785 ctx m h0 h7 h17 h27 h32 h45 h65 h79 h124 h126 h140 h160 h182)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL20 (r1833 m) h124 (Seeds.swap_last h142) (Seeds.swap_last h160))
    (fun h143 => ctx.cL510 (r3072 m) (Seeds.swap_last (Seeds.swap_first h45)) h143 (Seeds.swap_last h27) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h0))

theorem t9787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t9786 ctx m h0 h7 h17 h27 h32 h45 h65 h79 h124 h126 h160 h182)
    (fun h127 => ctx.cL943 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h27 h45 h127)
    (fun h128 => ctx.cL0 (r27 m) (Seeds.swap_last h0) h32 (Seeds.swap_last h128))
    (fun h129 => ctx.cL1 (r1753 m) (Seeds.swap_last h69) (Seeds.swap_last h129))
    (fun h130 => ctx.cL20 (r3999 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h131 => ctx.cL1 (r2673 m) h131 h160)

theorem t9788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t9787 ctx m h0 h7 h17 h27 h32 h45 h65 h69 h79 h124 h160 h182)
    (fun h80 => ctx.cL960 (r126 m) h7 h0 h17 h80 h69 h27 h45)
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t9789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h101 : W101 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t9776 ctx m h0 h7 h17 h27 h32 h45 h65 h66 h101 h124 h160 h182)
    (fun h67 => ctx.cL948 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h67 h27)
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => t9788 ctx m h0 h7 h17 h27 h32 h45 h65 h69 h124 h160 h182)
    (fun h70 => ctx.cL20 (r3249 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70))
    (fun h71 => ctx.cL0 (r3249 m) (Seeds.swap_first h65) (Seeds.swap_last h101) h71)

theorem t9790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h101 : W101 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL1 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1857 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h159 => ctx.cL899 (r126 m) h7 h0 h17 h27 h45 (Seeds.swap_first h159))
    (fun h160 => t9789 ctx m h0 h7 h17 h27 h32 h45 h65 h101 h124 h160 h182)
    (fun h161 => ctx.cL0 (r1857 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_last h161))

theorem t9791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL941 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h27) (Seeds.swap_last h0) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h17))
    (fun h97 => ctx.cL901 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h97) (Seeds.swap_first h17) (Seeds.swap_first h27) h7 (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h98 => ctx.cL1 (r531 m) (Seeds.swap_last h32) h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r1095 m) h45 (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t9790 ctx m h0 h7 h17 h27 h32 h45 h65 h101 h124 h182)

theorem t9792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h41 : W41 m) (h65 : W65 m) (h69 : W69 m) (h102 : W102 m) (h110 : W110 m) (h124 : W124 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL727 (r1 m) h0 h7 h20 h27 h41 h65 h124)
    (fun h21 => ctx.cL1017 (r1 m) h0 h7 h21 h27 h41 h102 h124)
    (fun h22 => ctx.cL855 (r4386 m) (Seeds.swap_first h110) (Seeds.swap_first h41) (Seeds.swap_first h22) (Seeds.swap_last h32) (Seeds.swap_first h69) (Seeds.swap_last h0))
    (fun h23 => ctx.cL36 (r3607 m) (Seeds.swap_first h32) (Seeds.swap_first h17) h41 h23)

theorem t9793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h102 : W102 m) (h110 : W110 m) (h124 : W124 m) (h126 : W126 m) (h159 : W159 m) : False :=
  branch6 m
    (fun h36 => ctx.cL422 (r765 m) (Seeds.swap_first h36) h27 h32 h46 h159 (Seeds.swap_last h102))
    (fun h37 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h38 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL1016 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_first h32) (Seeds.swap_last h110) h40)
    (fun h41 => t9792 ctx m h0 h7 h17 h27 h32 h41 h65 h69 h102 h110 h124)

theorem t9794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h102 : W102 m) (h124 : W124 m) (h126 : W126 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r353 m) (Seeds.swap_last h102) (Seeds.swap_last h108))
    (fun h109 => ctx.cL478 (r2229 m) (Seeds.swap_first h102) h65 h100 h109 (Seeds.swap_first h69) h182 h79)
    (fun h110 => t9793 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h102 h110 h124 h126 h159)
    (fun h111 => ctx.cL1 (r2657 m) h100 h111)
    (fun h112 => ctx.cL309 (r2273 m) (Seeds.swap_last (Seeds.swap_first h102)) h112 h100 (Seeds.swap_first h69) (Seeds.swap_first h182) (Seeds.swap_last h79))
    (fun h113 => ctx.cL481 (r2229 m) (Seeds.swap_first h102) h65 h100 (Seeds.swap_last (Seeds.swap_first h113)) (Seeds.swap_first h69) h182 h79)

theorem t9795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h73 : W73 m) (h103 : W103 m) (h143 : W143 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1047 (r1 m) h0 h7 h27 h48 h65 h73)
    (fun h49 => ctx.cL1 (r459 m) (Seeds.swap_last h49) (Seeds.swap_last h103))
    (fun h50 => ctx.cL1048 (r1 m) h0 h7 h21 h27 h50 h73)
    (fun h51 => ctx.cL806 (r1581 m) (Seeds.swap_first h21) (Seeds.swap_first h7) (Seeds.swap_last h143) h51 h46)
    (fun h52 => ctx.cL1049 (r3735 m) (Seeds.swap_first h46) (Seeds.swap_first h32) h27 h52 h103)
    (fun h53 => ctx.cL858 (r1 m) h0 h7 h21 h27 h53 h73)

theorem t9796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h73 : W73 m) (h103 : W103 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1046 (r1 m) h0 h7 h20 h27 h65 h73)
    (fun h21 => t9795 ctx m h0 h7 h21 h27 h32 h46 h65 h73 h103 h143)
    (fun h22 => ctx.cL1050 (r1 m) h0 h7 h22 h73 h103 h124)
    (fun h23 => ctx.cL948 (r127 m) h7 h0 h23 (Seeds.swap_first h65) h73 h27)

theorem t9797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h32 : W32 m) (h65 : W65 m) (h69 : W69 m) (h74 : W74 m) (h79 : W79 m) (h100 : W100 m) (h103 : W103 m) (h182 : W182 m) : False :=
  branch15 m
    (fun h90 => ctx.cL604 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) h74 (Seeds.swap_first h90) h100)
    (fun h91 => ctx.cL601 (r527 m) h91 (Seeds.swap_last h79) h69 (Seeds.swap_first h100) h74 (Seeds.swap_first h65))
    (fun h92 => ctx.cL1 (r635 m) h74 h92)
    (fun h93 => ctx.cL1051 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) h74 h79 h93 h103)
    (fun h94 => ctx.cL1052 (r4580 m) (Seeds.swap_first h94) (Seeds.swap_first h74) h69 h17 h0 (Seeds.swap_last h32))
    (fun h95 => ctx.cL1053 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) h74 h79 (Seeds.swap_last h95) h100)

theorem t9798 (ctx : Inputs G) (m : Model G) (h32 : W32 m) (h65 : W65 m) (h69 : W69 m) (h76 : W76 m) (h79 : W79 m) (h100 : W100 m) (h103 : W103 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch34 m
    (fun h204 => ctx.cL1 (r2603 m) (Seeds.swap_last h159) h204)
    (fun h205 => ctx.cL1 (r2717 m) (Seeds.swap_last h100) h205)
    (fun h206 => ctx.cL1023 (r3251 m) (Seeds.swap_first h65) (Seeds.swap_first h103) (Seeds.swap_last h100) h206 (Seeds.swap_first h79) (Seeds.swap_last h76) (Seeds.swap_first h69))
    (fun h207 => ctx.cL18 (r2950 m) (Seeds.swap_first h103) h207 (Seeds.swap_last h32))
    (fun h208 => ctx.cL1024 (r1981 m) h182 (Seeds.swap_last h69) (Seeds.swap_first h79) (Seeds.swap_last h76) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h208))
    (fun h209 => ctx.cL18 (r3904 m) (Seeds.swap_first h182) h209 (Seeds.swap_last h76))

theorem t9799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h103 : W103 m) (h124 : W124 m) (h143 : W143 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch12 m
    (fun h72 => ctx.cL18 (r164 m) h72 h103 (Seeds.swap_last h124))
    (fun h73 => t9796 ctx m h0 h7 h27 h32 h46 h65 h73 h103 h124 h143)
    (fun h74 => t9797 ctx m h0 h17 h32 h65 h69 h74 h79 h100 h103 h182)
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => t9798 ctx m h32 h65 h69 h76 h79 h100 h103 h159 h182)
    (fun h77 => ctx.cL1022 (r3250 m) (Seeds.swap_first h65) (Seeds.swap_first h103) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h7) h77 (Seeds.swap_last h0))

theorem t9800 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h104 : W104 m) (h126 : W126 m) (h169 : W169 m) (h176 : W176 m) (h182 : W182 m) : False :=
  branch15 m
    (fun h90 => ctx.cL1025 (r1924 m) h17 (Seeds.swap_first h90) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h169)))
    (fun h91 => ctx.cL1054 (r3643 m) (Seeds.swap_first h91) (Seeds.swap_first h17) (Seeds.swap_last h79) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h176)) h7)
    (fun h92 => ctx.cL602 (r171 m) (Seeds.swap_last h7) h79 h17 h92 h46 h176)
    (fun h93 => ctx.cL1 (r1925 m) h17 h93)
    (fun h94 => ctx.cL480 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) h79 (Seeds.swap_last h94) h100 h104)
    (fun h95 => ctx.cL364 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) (Seeds.swap_last h95) h100 h104)

theorem t9801 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h104 : W104 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) (h169 : W169 m) (h182 : W182 m) : False :=
  branch29 m
    (fun h174 => ctx.cL848 (r3395 m) h143 (Seeds.swap_first h174) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h124) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h169)))
    (fun h175 => ctx.cL1 (r1313 m) (Seeds.swap_last h169) (Seeds.swap_last h175))
    (fun h176 => t9800 ctx m h7 h17 h32 h46 h65 h69 h79 h100 h104 h126 h169 h176 h182)
    (fun h177 => ctx.cL1 (r3395 m) h143 h177)
    (fun h178 => ctx.cL1055 (r2557 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) h104 (Seeds.swap_last h46) h178)
    (fun h179 => ctx.cL1027 (r3735 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h159)) h179 (Seeds.swap_first h169) h27 (Seeds.swap_last h104))

theorem t9802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h32 : W32 m) (h69 : W69 m) (h126 : W126 m) (h171 : W171 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1056 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last h20) (Seeds.swap_first h32) (Seeds.swap_first h171))
    (fun h21 => ctx.cL1057 (r859 m) h21 (Seeds.swap_first h0) (Seeds.swap_last h17) h126 h32 h171 h69)
    (fun h22 => ctx.cL1058 (r27 m) (Seeds.swap_last h0) h32 h22 (Seeds.swap_first h69) h171)
    (fun h23 => ctx.cL1059 (r1945 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last h23) (Seeds.swap_first h32) (Seeds.swap_first h171))

theorem t9803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h104 : W104 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch28 m
    (fun h168 => ctx.cL25 (r4137 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h126)) h168)
    (fun h169 => t9801 ctx m h7 h17 h27 h32 h46 h65 h69 h79 h100 h104 h124 h126 h143 h159 h169 h182)
    (fun h170 => ctx.cL179 (r2331 m) (Seeds.swap_last (Seeds.swap_first h27)) h159 h170 h104 (Seeds.swap_last h46))
    (fun h171 => t9802 ctx m h0 h7 h17 h32 h69 h126 h171)
    (fun h172 => ctx.cL1030 (r2331 m) (Seeds.swap_last (Seeds.swap_first h27)) h159 h172 h104 (Seeds.swap_last h46))
    (fun h173 => ctx.cL18 (r3653 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h173) h104)

theorem t9804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch17 m
    (fun h102 => t9794 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h102 h124 h126 h159 h182)
    (fun h103 => t9799 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h103 h124 h143 h159 h182)
    (fun h104 => t9803 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h104 h124 h126 h143 h159 h182)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL967 (r2331 m) (Seeds.swap_last (Seeds.swap_first h27)) h159 (Seeds.swap_last h32) (Seeds.swap_last h106) (Seeds.swap_last h46))
    (fun h107 => ctx.cL68 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) h79 h100 (Seeds.swap_last h107))

theorem t9805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL0 (r1599 m) (Seeds.swap_first h126) h124 h157)
    (fun h158 => ctx.cL20 (r1857 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_last h158))
    (fun h159 => t9804 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h124 h126 h143 h159 h182)
    (fun h160 => ctx.cL0 (r2331 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 (Seeds.swap_last h46))
    (fun h161 => ctx.cL20 (r1599 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h161))

theorem t9806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h124 : W124 m) (h126 : W126 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => ctx.cL329 (r171 m) (Seeds.swap_last h7) h79 h17 (Seeds.swap_first h139))
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL1 (r2001 m) (Seeds.swap_last h142) (Seeds.swap_last h182))
    (fun h143 => t9805 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h124 h126 h143 h182)

theorem t9807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h100 : W100 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t9806 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h124 h126 h182)
    (fun h127 => ctx.cL974 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_last h17) h46 h127 h65)
    (fun h128 => ctx.cL0 (r27 m) (Seeds.swap_last h0) h32 (Seeds.swap_last h128))
    (fun h129 => ctx.cL1 (r1753 m) (Seeds.swap_last h69) (Seeds.swap_last h129))
    (fun h130 => ctx.cL1 (r1977 m) (Seeds.swap_last h130) h182)
    (fun h131 => ctx.cL975 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h79 h27 (Seeds.swap_last h131))

theorem t9808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2221 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => ctx.cL329 (r1755 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h65) (Seeds.swap_first h98))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => t9807 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h100 h124 h182)
    (fun h101 => ctx.cL20 (r4093 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t9809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t9808 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h79 h124 h182)
    (fun h80 => ctx.cL976 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h46) h0 h27 h124)
    (fun h81 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h82 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h83 => ctx.cL20 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t9810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL961 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h0 (Seeds.swap_last h65) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h67 => ctx.cL948 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h67 h27)
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => t9809 ctx m h0 h7 h17 h27 h32 h46 h65 h69 h124 h182)
    (fun h70 => ctx.cL1 (r1971 m) (Seeds.swap_last h70) h182)
    (fun h71 => ctx.cL18 (r968 m) h27 h46 h71)

theorem t9811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => ctx.cL25 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h42)
    (fun h43 => ctx.cL940 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h43) (Seeds.swap_last h17) (Seeds.swap_last h32))
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => t9791 ctx m h0 h7 h17 h27 h32 h45 h65 h124 h182)
    (fun h46 => t9810 ctx m h0 h7 h17 h27 h32 h46 h65 h124 h182)
    (fun h47 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t9812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => ctx.cL897 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 (Seeds.swap_last h17) h65 (Seeds.swap_first h180))
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => t9811 ctx m h0 h7 h17 h27 h32 h65 h124 h182)
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => ctx.cL898 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 (Seeds.swap_last h17) h65 h184)
    (fun h185 => ctx.cL977 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h27 h185)

theorem t9813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t9764 ctx m h0 h7 h17 h27 h31 h65 h124)
    (fun h32 => t9812 ctx m h0 h7 h17 h27 h32 h65 h124)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL727 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 (Seeds.swap_last h17) h124 h65)
    (fun h35 => ctx.cL978 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h35 h124)

theorem t9814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.ct9463 m h0 h7 h14 h27 h65 h124)
    (fun h15 => ctx.ct9631 m h0 h7 h15 h27 h65 h124)
    (fun h16 => ctx.ct9731 m h0 h7 h16 h27 h65 h124)
    (fun h17 => t9813 ctx m h0 h7 h17 h27 h65 h124)

theorem K74 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) : False :=
  t9814 ctx m h0 h7 h27 h65 h124

theorem t9815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h181 => ctx.cL680 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h31 h181)
    (fun h182 => ctx.cL681 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h47 (Seeds.swap_last h182))
    (fun h183 => ctx.cL334 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_last h47) h183)
    (fun h184 => K74 ctx (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h64) h69 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL538 m h0 h7 h14 h27 h79 h185)

theorem t9816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL805 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 (Seeds.swap_last h125) (Seeds.swap_last h7))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => t9815 ctx m h0 h7 h14 h27 h31 h47 h64 h69 h79 h98 h130)
    (fun h65 => ctx.cL715 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h79 h31)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨K74 ctx, t9816 ctx⟩

end SevenDirections.Checked.B125
