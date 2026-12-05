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
import FourLabels40

/-! Conditional deductions for the seven-point chord proof, block 114. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B113

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL19 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W121 m → W138 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL177 : ∀ m : Model G, W0 m → W8 m → W17 m → W67 m → W139 m → W180 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL104 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W65 m → False
  cL176 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W65 m → W98 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL584 : ∀ m : Model G, W0 m → W7 m → W45 m → W69 m → W125 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL333 : ∀ m : Model G, W0 m → W8 m → W65 m → W142 m → W157 m → False
  cL387 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W43 m → W81 m → False
  cL399 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W181 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL654 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W125 m → W138 m → False
  cL428 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W120 m → W158 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL672 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W65 m → False
  cL561 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W67 m → W139 m → False
  cL700 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W83 m → W125 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  cL364 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W160 m → False
  cL608 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W180 m → False
  cL619 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W101 m → W120 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL625 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W142 m → W183 m → False
  cL343 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W69 m → W82 m → False
  cL609 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W123 m → False
  cL695 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W120 m → W131 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL624 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W158 m → False
  cL497 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W141 m → W161 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL421 : ∀ m : Model G, W0 m → W8 m → W29 m → W101 m → W123 m → W182 m → False
  cL697 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W43 m → W64 m → False
  cL521 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W46 m → W139 m → False
  cL413 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W120 m → W130 m → False
  cL629 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W82 m → W120 m → False
  cL495 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W122 m → W126 m → W158 m → False
  cL522 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W127 m → W140 m → W159 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL823 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W128 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL971 : ∀ m : Model G, W0 m → W7 m → W14 m → W100 m → W124 m → W127 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL771 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W158 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL991 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W181 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL1037 : ∀ m : Model G, W0 m → W7 m → W28 m → W120 m → W142 m → W184 m → False
  cL890 : ∀ m : Model G, W0 m → W7 m → W29 m → W96 m → W124 m → W142 m → False
  cL778 : ∀ m : Model G, W0 m → W7 m → W29 m → W101 m → W141 m → W160 m → False
  cL939 : ∀ m : Model G, W0 m → W7 m → W29 m → W141 m → W156 m → W184 m → False
  cL860 : ∀ m : Model G, W0 m → W7 m → W42 m → W126 m → W143 m → W180 m → False
  ct8837 : ∀ m : Model G, W0 m → W7 m → W31 m → W46 m → W98 m → W120 m → W160 m → False
  ct8838 : ∀ m : Model G, W0 m → W7 m → W33 m → W46 m → W83 m → W98 m → W120 m → W139 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL834 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → W160 m → False
  cL1052 : ∀ m : Model G, W0 m → W7 m → W122 m → W127 m → W142 m → W180 m → False
  cL984 : ∀ m : Model G, W0 m → W8 m → W14 m → W61 m → W127 m → W157 m → False
  cL763 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W183 m → False
  cL956 : ∀ m : Model G, W0 m → W8 m → W16 m → W63 m → W101 m → W121 m → False
  cL743 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W100 m → W120 m → False
  cL790 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W121 m → W141 m → False
  cL812 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W141 m → W184 m → False
  cL1029 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W63 m → W141 m → False
  cL959 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W99 m → W129 m → False
  cL856 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W127 m → W185 m → False
  cL757 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W139 m → W184 m → False
  cL738 : ∀ m : Model G, W0 m → W8 m → W17 m → W65 m → W100 m → W156 m → False
  cL836 : ∀ m : Model G, W0 m → W8 m → W32 m → W83 m → W129 m → W139 m → False
  cL980 : ∀ m : Model G, W0 m → W8 m → W34 m → W61 m → W101 m → W126 m → False
  cL901 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W98 m → W185 m → False
  ct8912 : ∀ m : Model G, W0 m → W8 m → W13 m → W29 m → W35 m → W47 m → W126 m → W140 m → W183 m → False

theorem t8839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h46 : W46 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.ct8838 m h0 h7 h33 h46 h83 h98 h120 h139 h160)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit100 (r3826 m) (Seeds.swap_last h141) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h120))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t8840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL778 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) h33 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL364 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h98) h120 (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t8839 ctx m h0 h7 h33 h46 h83 h98 h120 h160)

theorem t8841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct8837 m h0 h7 h31 h46 h98 h120 h160)
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => t8840 ctx m h0 h7 h33 h46 h98 h120 h160)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem L834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h46 : W46 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  t8841 ctx m h0 h7 h46 h98 h120 h160

theorem t8842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h122 : W122 m) (h127 : W127 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => ctx.cL625 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_first h122) h180 (Seeds.swap_last h142) (Seeds.swap_first h127))
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L1052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h122 : W122 m) (h127 : W127 m) (h142 : W142 m) (h180 : W180 m) : False :=
  t8842 ctx m h0 h7 h122 h127 h142 h180

theorem t8843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h101 : W101 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => ctx.cL431 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) (Seeds.swap_last h66) h27 (Seeds.swap_last h157))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL859 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h69) (Seeds.swap_first h101) h8 h157)
    (fun h70 => ctx.cL152 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h101) h61)
    (fun h71 => Seeds.unit66 (r1623 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t8844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => ctx.cK69 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_last h42) (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h99 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h100 => ctx.cL20 (r782 m) (Seeds.swap_first h42) h27 (Seeds.swap_first h100))
    (fun h101 => t8843 ctx m h0 h8 h14 h27 h31 h42 h61 h101 h127 h157)

theorem t8845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8844 ctx m h0 h8 h14 h27 h31 h42 h61 h127 h157)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL49 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h8 h157 h61)
    (fun h35 => Seeds.six14 (r180 m) h127 h42 (Seeds.swap_first h35) h61 h27 h0 (Seeds.swap_last h14))

theorem t8846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => ctx.cL20 (r3684 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h46) (Seeds.swap_first h27))
    (fun h99 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h100 => Seeds.six5 (r84 m) (Seeds.swap_last h127) h0 (Seeds.swap_first h100) (Seeds.swap_last h61) h31 h14)
    (fun h101 => ctx.cL20 (r4092 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t8847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h27 : W27 m) (h46 : W46 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8846 ctx m h0 h14 h27 h31 h46 h61 h127 h157)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL49 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h8 h157 h61)
    (fun h35 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))

theorem t8848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h27 : W27 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t8845 ctx m h0 h8 h14 h27 h42 h61 h127 h157)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => t8847 ctx m h0 h8 h14 h27 h46 h61 h127 h157)
    (fun h47 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t8849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h42 : W42 m) (h61 : W61 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.six66 (r482 m) (Seeds.swap_last h98) h61 (Seeds.swap_first h29) h0 (Seeds.swap_first h34) (Seeds.swap_last h42) (Seeds.swap_last h157))
    (fun h99 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h100 => ctx.cL428 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h100 (Seeds.swap_last h34) (Seeds.swap_last h8) (Seeds.swap_last h14))
    (fun h101 => Seeds.unit6 (r1154 m) (Seeds.swap_last h157) h34 h101)

theorem t8850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six4 (r924 m) h127 (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h29)) h61 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h42)) h31)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t8849 ctx m h0 h8 h14 h29 h34 h42 h61 h157)
    (fun h35 => Seeds.five0 (r3408 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h35))

theorem t8851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t8850 ctx m h0 h8 h14 h29 h42 h61 h127 h157)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.five35 (r158 m) h61 (Seeds.swap_last h14) h29 (Seeds.swap_first h46) (Seeds.swap_first h157))
    (fun h47 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t8852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => t8848 ctx m h0 h8 h14 h27 h61 h127 h157)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => t8851 ctx m h0 h8 h14 h29 h61 h127 h157)

theorem L984 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h61 : W61 m) (h127 : W127 m) (h157 : W157 m) : False :=
  t8852 ctx m h0 h8 h14 h61 h127 h157

theorem t8853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h101 : W101 m) : False :=
  branch20 m
    (fun h120 => Seeds.six35 (r1934 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h101) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h66)) h0 (Seeds.swap_last h8))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL609 m h0 h8 h16 h61 h82 h123)
    (fun h124 => Seeds.unit107 (r2115 m) h101 h42 (Seeds.swap_first h66) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t8854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL20 (r3324 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h97) (Seeds.swap_first h66))
    (fun h98 => ctx.cL1047 (r60 m) h42 h8 h16 h0 (Seeds.swap_first h82) (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h101 => t8853 ctx m h0 h8 h16 h42 h61 h66 h82 h101)

theorem t8855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => t8854 ctx m h0 h8 h16 h42 h61 h66 h82 h183)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL970 (r1934 m) h82 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h183) h0 (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL510 (r2882 m) (Seeds.swap_first h8) (Seeds.swap_first h45) (Seeds.swap_last h61) (Seeds.swap_first h183) h16 (Seeds.swap_last h66))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL47 (r272 m) h61 h66 (Seeds.swap_last h0) h47 h183)

theorem t8856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h82 : W82 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => t8855 ctx m h0 h8 h16 h61 h66 h82 h183)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL343 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h183) (Seeds.swap_last h8) h0)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h82 : W82 m) (h183 : W183 m) : False :=
  t8856 ctx m h0 h8 h16 h61 h82 h183

theorem t8857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h25 : W25 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL51 (r24 m) (Seeds.swap_last h0) h25 h32 h8 h16 (Seeds.swap_first h63) h121)
    (fun h33 => ctx.cL414 (r24 m) (Seeds.swap_last h0) h25 h33 h8 h66 h101)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL629 (r246 m) h25 (Seeds.swap_last h0) h35 (Seeds.swap_first h63) h66 h16 (Seeds.swap_last (Seeds.swap_first h121)))

theorem t8858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h121 : W121 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8857 ctx m h0 h8 h16 h25 h63 h66 h101 h121)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL329 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h63))
    (fun h28 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h29 => ctx.cL500 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h101) h66 (Seeds.swap_first h8))

theorem t8859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h63 : W63 m) (h101 : W101 m) (h121 : W121 m) : False :=
  branch11 m
    (fun h66 => t8858 ctx m h0 h8 h16 h63 h66 h101 h121)
    (fun h67 => Seeds.five21 (r4088 m) (Seeds.swap_first h101) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r1688 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h63 : W63 m) (h101 : W101 m) (h121 : W121 m) : False :=
  t8859 ctx m h0 h8 h16 h63 h101 h121

theorem t8860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch13 m
    (fun h78 => ctx.cL177 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h78) (Seeds.swap_first h16) (Seeds.swap_first h65) (Seeds.swap_last h0))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL51 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) h47 (Seeds.swap_first h65) (Seeds.swap_last h80) (Seeds.swap_last h120) h0)
    (fun h81 => ctx.cL973 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h16)) h0)
    (fun h82 => ctx.cL14 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h65) (Seeds.swap_last h82) (Seeds.swap_last h100))
    (fun h83 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)

theorem t8861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.cL413 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) h42 (Seeds.swap_first h65) (Seeds.swap_last h120) h0 h16)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL421 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h8) h44 (Seeds.swap_last h65) (Seeds.swap_last h100))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t8860 ctx m h0 h8 h16 h28 h47 h65 h100 h120)

theorem t8862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => t8861 ctx m h0 h8 h16 h28 h65 h100 h120)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h65 : W65 m) (h100 : W100 m) (h120 : W120 m) : False :=
  t8862 ctx m h0 h8 h16 h65 h100 h120

theorem t8863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h63 : W63 m) (h66 : W66 m) (h99 : W99 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL233 (r246 m) h25 (Seeds.swap_last h0) h99 h66 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h141))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL991 (r3006 m) (Seeds.swap_first h28) (Seeds.swap_first h8) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h99) h66)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t8864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => ctx.cL147 (r518 m) h80 (Seeds.swap_last h66) (Seeds.swap_last h96) h63 (Seeds.swap_last h141) (Seeds.swap_first h121))
    (fun h97 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t8863 ctx m h0 h8 h63 h66 h99 h121 h141)
    (fun h100 => Seeds.unit52 (r1688 m) h63 (Seeds.swap_first h66) h80 h100)
    (fun h101 => L956 ctx m h0 h8 h16 h63 h101 h121)

theorem t8865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h25 : W25 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL233 (r246 m) h25 (Seeds.swap_last h0) h99 h66 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h141))
    (fun h100 => ctx.cL69 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_last h100) h0 h16 h66)
    (fun h101 => Seeds.unit52 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h66) (Seeds.swap_first h64))

theorem t8866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8865 ctx m h0 h8 h16 h25 h64 h66 h80 h121 h141)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h29 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))

theorem t8867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h80 : W80 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t8864 ctx m h0 h8 h16 h63 h66 h80 h121 h141)
    (fun h64 => t8866 ctx m h0 h8 h16 h64 h66 h80 h121 h141)
    (fun h65 => ctx.cL290 m h0 h8 h16 h65 h121 h141)

theorem t8868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t8867 ctx m h0 h8 h16 h66 h80 h121 h141)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r3564 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h0))
    (fun h83 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)

theorem L790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h121 : W121 m) (h141 : W141 m) : False :=
  t8868 ctx m h0 h8 h16 h66 h121 h141

theorem t8869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h80 : W80 m) (h101 : W101 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => ctx.cL495 (r3680 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h101) (Seeds.swap_last h42) (Seeds.swap_first h16) (Seeds.swap_last h61) (Seeds.swap_last h8) h0)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL139 (r3012 m) (Seeds.swap_first h45) (Seeds.swap_first h8) (Seeds.swap_first h141) (Seeds.swap_last h80) (Seeds.swap_last h61) (Seeds.swap_first h0))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL608 (r4080 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h8) (Seeds.swap_last h61) h0)

theorem t8870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit6 (r320 m) (Seeds.swap_last h96) h80 h184)
    (fun h97 => Seeds.unit60 (r1355 m) h141 (Seeds.swap_first h66) (Seeds.swap_first h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL697 (r158 m) h66 h61 h0 h80 (Seeds.swap_first h16) (Seeds.swap_last h8) h99)
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => t8869 ctx m h0 h8 h16 h61 h80 h101 h141)

theorem t8871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h80 : W80 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h61 => t8870 ctx m h0 h8 h16 h61 h66 h80 h141 h184)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit52 (r518 m) h80 (Seeds.swap_last h66) h63 (Seeds.swap_first h184))
    (fun h64 => ctx.cL19 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_last h184) h0 h66)
    (fun h65 => Seeds.five2 (r2928 m) (Seeds.swap_first h65) (Seeds.swap_first h8) (Seeds.swap_last h80) (Seeds.swap_last h184))

theorem t8872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => t8871 ctx m h0 h8 h16 h66 h80 h141 h184)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit61 (r3564 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h141) (Seeds.swap_last h16) (Seeds.swap_last h0))
    (fun h83 => ctx.cL20 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 h16)

theorem L812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h66 : W66 m) (h141 : W141 m) (h184 : W184 m) : False :=
  t8872 ctx m h0 h8 h16 h66 h141 h184

theorem t8873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL900 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h158 => ctx.cL624 m h0 h8 h29 h63 h141 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL690 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h121) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h0))
    (fun h161 => ctx.cL497 m h0 h8 h29 h63 h141 h161)

theorem t8874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL561 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h121 => t8873 ctx m h0 h8 h17 h29 h63 h121 h141)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L1029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h141 : W141 m) : False :=
  t8874 ctx m h0 h8 h17 h29 h63 h141

theorem t8875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL297 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 (Seeds.swap_last h8) (Seeds.swap_first h32) (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL927 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h161 => Seeds.unit60 (r2046 m) (Seeds.swap_last h8) (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t8876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h32 : W32 m) (h46 : W46 m) (h99 : W99 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => ctx.cL970 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_last h99) (Seeds.swap_last h138) (Seeds.swap_last h0))
    (fun h139 => t8875 ctx m h0 h8 h17 h32 h46 h99 h129 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit60 (r653 m) h99 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t8877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h99 : W99 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last h31))
    (fun h32 => t8876 ctx m h0 h8 h17 h32 h46 h99 h129)
    (fun h33 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)

theorem L959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h46 : W46 m) (h99 : W99 m) (h129 : W129 m) : False :=
  t8877 ctx m h0 h8 h17 h46 h99 h129

theorem t8878 (ctx : Inputs G) (m : Model G) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h32 : W32 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL20 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h140 => ctx.cL700 (r872 m) h120 h127 h140 (Seeds.swap_first h8) (Seeds.swap_first h32) h185)
    (fun h141 => Seeds.six8 (r12 m) (Seeds.swap_first h185) h25 h127 h141 h120 h32)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t8879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.five21 (r2910 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) h185 h66 h34)
    (fun h67 => ctx.cL342 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) (Seeds.swap_first h127) h17)
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => ctx.cL377 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 (Seeds.swap_last h17) h120 h71 (Seeds.swap_last (Seeds.swap_first h185)))

theorem t8880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h25 : W25 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => t8878 ctx m h8 h17 h25 h32 h120 h127 h185)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t8879 ctx m h0 h8 h17 h34 h63 h120 h127 h185)
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t8881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8880 ctx m h0 h8 h17 h25 h63 h120 h127 h185)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL329 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h63))
    (fun h28 => ctx.cL654 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h29 => ctx.cL584 (r872 m) h120 h127 (Seeds.swap_last h17) (Seeds.swap_last h29) h185)

theorem t8882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h66 : W66 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL176 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) h80 (Seeds.swap_first h0) (Seeds.swap_last h17))
    (fun h81 => ctx.cL104 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h138) h81 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t8883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t8882 ctx m h0 h8 h17 h63 h66 h124 h138 h185)
    (fun h67 => ctx.cL342 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) (Seeds.swap_first h127) h17)
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => L812 ctx (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h8))

theorem t8884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t8883 ctx m h0 h8 h17 h63 h124 h127 h138 h185)
    (fun h139 => ctx.cL20 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h140 => ctx.cL672 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h8)) h140 (Seeds.swap_first h0))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t8885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t8881 ctx m h0 h8 h17 h63 h120 h127 h185)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t8884 ctx m h0 h8 h17 h63 h124 h127 h185)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h127 : W127 m) (h185 : W185 m) : False :=
  t8885 ctx m h0 h8 h17 h63 h127 h185

theorem t8886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h42 : W42 m) (h68 : W68 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => ctx.cL939 (r60 m) h42 h8 (Seeds.swap_first h17) (Seeds.swap_first h124) h128 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h129 => ctx.cL329 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) h0)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t8887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h42 : W42 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL521 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h81 h0 h63 (Seeds.swap_last h8) (Seeds.swap_last h42))
    (fun h67 => Seeds.unit100 (r2390 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h67) h139)
    (fun h68 => t8886 ctx m h0 h8 h17 h42 h68 h124 h139 h184)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t8888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h42 : W42 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => ctx.cL249 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h78) (Seeds.swap_first h0) (Seeds.swap_last h17))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h81 => t8887 ctx m h0 h8 h17 h42 h63 h81 h124 h139 h184)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL68 (r362 m) h8 h42 h83 h17 (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h184)))

theorem t8889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL86 (r252 m) h31 (Seeds.swap_last h0) h66 (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h156)) h184)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => ctx.cL522 (r1020 m) h156 (Seeds.swap_last h28) (Seeds.swap_first h31) (Seeds.swap_first h44) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t8890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => t8889 ctx m h0 h17 h28 h31 h44 h63 h83 h156 h184)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL1047 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h124) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h83))
    (fun h159 => ctx.cL8 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t8891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => ctx.cL249 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h78) (Seeds.swap_first h0) (Seeds.swap_last h17))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h81 => ctx.cL448 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h17) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t8890 ctx m h0 h17 h28 h31 h44 h63 h83 h124 h139 h184)

theorem t8892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL399 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 (Seeds.swap_last h17) (Seeds.swap_last h96) h184)
    (fun h97 => ctx.cL92 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h97))
    (fun h98 => ctx.cL333 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h98 (Seeds.swap_first h139) h17)
    (fun h99 => ctx.cL342 (r2724 m) (Seeds.swap_last h184) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h100 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => ctx.cL619 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_last h63) h101 (Seeds.swap_last h184) h0)

theorem t8893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h44 : W44 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8891 ctx m h0 h8 h17 h28 h31 h44 h63 h124 h139 h184)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t8892 ctx m h0 h8 h17 h28 h33 h44 h63 h124 h139 h184)
    (fun h34 => ctx.cL344 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h0) (Seeds.swap_last h44) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r3534 m) (Seeds.swap_last h63) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t8894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL52 (r246 m) h25 (Seeds.swap_last h0) (Seeds.swap_first h63) h17 (Seeds.swap_last (Seeds.swap_first h124)) h139)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL329 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h63))
    (fun h28 => t8893 ctx m h0 h8 h17 h28 h44 h63 h124 h139 h184)
    (fun h29 => ctx.cL695 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_last h44) (Seeds.swap_first h124) h0 h17)

theorem t8895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h124 : W124 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t8888 ctx m h0 h8 h17 h42 h63 h124 h139 h184)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t8894 ctx m h0 h8 h17 h44 h63 h124 h139 h184)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL80 m h0 h8 h17 h46 h63 h184)
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t8896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL448 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h184 h0 h17)
    (fun h121 => ctx.cL8 (r3036 m) (Seeds.swap_first h139) (Seeds.swap_first h8) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => t8895 ctx m h0 h8 h17 h63 h124 h139 h184)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h139 : W139 m) (h184 : W184 m) : False :=
  t8896 ctx m h0 h8 h17 h63 h139 h184

theorem t8897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h65 : W65 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL667 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h8) h156 (Seeds.swap_last h65) (Seeds.swap_last h100))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r360 m) h8 (Seeds.swap_last h25) (Seeds.swap_last h123))
    (fun h124 => ctx.cK69 (r24 m) (Seeds.swap_last h0) h25 h8 h65 h124)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t8898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h44 : W44 m) (h65 : W65 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => ctx.cL753 (r386 m) (Seeds.swap_last h8) h78 (Seeds.swap_last h44) h17 h156)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL971 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h81) (Seeds.swap_first h65) h156 h17 h0)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL6 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h42) (Seeds.swap_first h17))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => t8898 ctx m h0 h8 h17 h44 h65 h100 h156)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r1034 m) (Seeds.swap_last h156) h46 h100)
    (fun h47 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t8900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h65 : W65 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8897 ctx m h0 h8 h25 h65 h100 h156)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => t8899 ctx m h0 h8 h17 h28 h65 h100 h156)
    (fun h29 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h65 : W65 m) (h100 : W100 m) (h156 : W156 m) : False :=
  t8900 ctx m h0 h8 h17 h65 h100 h156

theorem t8901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h46 : W46 m) (h83 : W83 m) (h97 : W97 m) (h129 : W129 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL771 (r1118 m) h139 (Seeds.swap_last h120) h156 h129 (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h121 => ctx.cL69 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h32)) h139 (Seeds.swap_first h8) (Seeds.swap_last h15))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => ctx.cL667 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 (Seeds.swap_last h46) (Seeds.swap_first h124) (Seeds.swap_first h15) h129)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t8902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h46 : W46 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit52 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h97 => t8901 ctx m h0 h8 h15 h32 h46 h83 h97 h129 h139 h156)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL177 (r2366 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h99) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h100 => Seeds.unit72 (r688 m) h100 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h156) h8 (Seeds.swap_last h32))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t8903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1037 (r362 m) h8 h42 h83 (Seeds.swap_first h139) h156 h129)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => t8902 ctx m h0 h8 h15 h32 h46 h83 h129 h139 h156)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h15 : W15 m) (h32 : W32 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t8903 ctx m h0 h8 h15 h32 h83 h129 h139 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit66 (r1981 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h158) (Seeds.swap_first h139))
    (fun h159 => ctx.cL20 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129)
    (fun h160 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit60 (r2046 m) (Seeds.swap_last h8) (Seeds.swap_last h32) (Seeds.swap_last h161))

theorem t8905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => ctx.cL3 (r486 m) h32 (Seeds.swap_last h13) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t8904 ctx m h0 h8 h15 h32 h83 h129 h139)
    (fun h16 => Seeds.five2 (r54 m) h8 (Seeds.swap_last h0) h16 h83)
    (fun h17 => ctx.cL141 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h0) (Seeds.swap_last h8))

theorem L836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h32 : W32 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) : False :=
  t8905 ctx m h0 h8 h32 h83 h129 h139

theorem t8906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h61 : W61 m) (h101 : W101 m) (h126 : W126 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL14 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h27) (Seeds.swap_last h101) (Seeds.swap_last h34))
    (fun h28 => ctx.cL608 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_last h61) h0 h34 h126)
    (fun h29 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem L980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h61 : W61 m) (h101 : W101 m) (h126 : W126 m) : False :=
  t8906 ctx m h0 h8 h34 h61 h101 h126

theorem t8907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h45 : W45 m) (h78 : W78 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r128 m) h13 h78)
    (fun h14 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => ctx.cL6 (r1524 m) (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_first h15) (Seeds.swap_first h45) (Seeds.swap_last h25))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL584 (r1524 m) (Seeds.swap_last (Seeds.swap_first h78)) h17 h0 (Seeds.swap_first h185) (Seeds.swap_first h45))

theorem t8908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h25 : W25 m) (h34 : W34 m) (h63 : W63 m) (h78 : W78 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL387 (r362 m) h8 h42 (Seeds.swap_last h25) h78 (Seeds.swap_last h98) h34)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => t8907 ctx m h0 h8 h25 h34 h45 h78 h185)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL860 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h0))

theorem t8909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h63 : W63 m) (h78 : W78 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t8908 ctx m h0 h8 h25 h34 h63 h78 h98 h185)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL329 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h63))
    (fun h28 => ctx.cL16 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28) (Seeds.swap_first h63))
    (fun h29 => ctx.cL690 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h63)) h98 (Seeds.swap_last h185) (Seeds.swap_last h34) h78)

theorem t8910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h63 : W63 m) (h81 : W81 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL899 (r3132 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) h42 (Seeds.swap_last h98) (Seeds.swap_first h34))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL237 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h34)) h0)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL860 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h0))

theorem t8911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h63 : W63 m) (h98 : W98 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => t8909 ctx m h0 h8 h34 h63 h78 h98 h185)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t8910 ctx m h0 h8 h34 h63 h81 h98 h185)
    (fun h82 => ctx.cL20 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h34 : W34 m) (h63 : W63 m) (h98 : W98 m) (h185 : W185 m) : False :=
  t8911 ctx m h0 h8 h34 h63 h98 h185

theorem t8912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL823 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) h126 (Seeds.swap_last h183) (Seeds.swap_first h47))
    (fun h68 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL68 (r132 m) h13 h0 h69 (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h126)) h183)
    (fun h70 => ctx.cL890 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h13)) (Seeds.swap_first h70) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L834 ctx, L1052 ctx, L984 ctx, L763 ctx, L956 ctx, L743 ctx, L790 ctx, L812 ctx, L1029 ctx, L959 ctx, L856 ctx, L757 ctx, L738 ctx, L836 ctx, L980 ctx, L901 ctx, t8912 ctx⟩

end SevenDirections.Checked.B113
