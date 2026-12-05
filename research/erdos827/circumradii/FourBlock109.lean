import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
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
import FourLabels30
import FourLabels31
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40

/-! Conditional deductions for the seven-point chord proof, block 110. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B109

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL64 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W99 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL108 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W65 m → W80 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL650 : ∀ m : Model G, W0 m → W8 m → W34 m → W69 m → W141 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL501 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W181 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL685 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W81 m → W121 m → False
  cL426 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W47 m → W141 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL616 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W70 m → W127 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL471 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W79 m → W101 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL606 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W161 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL349 : ∀ m : Model G, W0 m → W7 m → W31 m → W80 m → W127 m → W143 m → False
  cL623 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W100 m → W157 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL516 : ∀ m : Model G, W0 m → W7 m → W34 m → W124 m → W130 m → W184 m → False
  cL612 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W83 m → W129 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL644 : ∀ m : Model G, W0 m → W8 m → W34 m → W61 m → W129 m → W181 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False
  cL491 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W43 m → W66 m → W124 m → False
  cL509 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W120 m → W143 m → False
  cL536 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W33 m → W64 m → W121 m → False
  cL707 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W121 m → W182 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL957 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W185 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL820 : ∀ m : Model G, W0 m → W8 m → W67 m → W123 m → W142 m → False
  cL1046 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W67 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL858 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W47 m → W67 m → False
  cL966 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W67 m → W122 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W130 m → False
  cL724 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W185 m → False
  cL737 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W126 m → False
  cL978 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W83 m → W121 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL897 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W124 m → W180 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL916 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W83 m → W127 m → False
  cL953 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W159 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL976 : ∀ m : Model G, W0 m → W7 m → W26 m → W139 m → W161 m → W180 m → False
  cL1041 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W97 m → W181 m → False
  cL745 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W129 m → W185 m → False
  ct8532 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W31 m → W65 m → W71 m → W130 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1008 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W130 m → W160 m → False
  cL811 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W141 m → W184 m → False
  cL859 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W80 m → W130 m → False
  cL842 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W98 m → W141 m → False
  cL1021 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W129 m → W159 m → False
  cL961 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W141 m → W159 m → False
  cL826 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W129 m → False
  cL852 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W101 m → W125 m → False
  cL965 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W125 m → W180 m → False
  cL1003 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W96 m → W182 m → False
  cL929 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W67 m → W184 m → False
  cL878 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W96 m → W125 m → False
  cL774 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → W184 m → False
  ct8609 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W68 m → W125 m → W128 m → W161 m → W184 m → False

theorem t8533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h71 : W71 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct8532 m h0 h7 h15 h27 h31 h65 h71 h130 h160)
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL350 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h65) (Seeds.swap_first h7))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t8534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cL426 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h160 h130 h66)
    (fun h67 => ctx.cL460 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h130 h7 (Seeds.swap_first h67))
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => Seeds.unit60 (r3523 m) (Seeds.swap_last h27) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t8533 ctx m h0 h7 h15 h27 h65 h71 h130 h160)

theorem t8535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h15 => t8534 ctx m h0 h7 h15 h27 h65 h120 h130 h160)
    (fun h16 => ctx.cL731 m h0 h7 h16 h27 h65 h130)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t8536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => t8535 ctx m h0 h7 h27 h65 h120 h130 h160)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL14 (r2330 m) (Seeds.swap_last (Seeds.swap_first h27)) h160 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h130 : W130 m) (h160 : W160 m) : False :=
  t8536 ctx m h0 h7 h27 h65 h130 h160

theorem t8537 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h120 : W120 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h80 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL431 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_first h0) (Seeds.swap_last h27))
    (fun h83 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))

theorem t8538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t8537 ctx m h0 h7 h27 h65 h120 h141 h184)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h141 : W141 m) (h184 : W184 m) : False :=
  t8538 ctx m h0 h7 h27 h65 h141 h184

theorem t8539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h97 : W97 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => Seeds.six72 m h156 h0 h7 h61 h120 h15 h66)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h125 => ctx.cL349 (r2342 m) (Seeds.swap_first h156) h125 (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h46) (Seeds.swap_first h7))

theorem t8540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cK55 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_first h42) (Seeds.swap_last h35) (Seeds.swap_first h97))
    (fun h43 => ctx.cL866 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) h15 (Seeds.swap_first h35) (Seeds.swap_first h130))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t8539 ctx m h0 h7 h15 h28 h35 h46 h61 h66 h97 h156)
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t8541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t8540 ctx m h0 h7 h15 h28 h35 h61 h66 h80 h97 h130 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL501 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h130) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h159 => Seeds.six12 (r446 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h15) (Seeds.swap_last h97) (Seeds.swap_last h61) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h80))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.five0 (r1838 m) h130 (Seeds.swap_last (Seeds.swap_first h66)) h161 (Seeds.swap_last (Seeds.swap_first h97)))

theorem t8542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h80 : W80 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8541 ctx m h0 h7 h15 h28 h35 h61 h66 h80 h97 h130)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL143 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h35) h63 (Seeds.swap_first h28))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL707 (r1950 m) h130 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h28))

theorem t8543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h80 : W80 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => ctx.cL604 m h0 h7 h28 h35 h67 h120)
    (fun h121 => ctx.cL229 (r126 m) h7 h0 (Seeds.swap_first h65) h35 h97 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL820 (r276 m) h67 (Seeds.swap_last h0) h80 (Seeds.swap_last h130) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h67 : W67 m) (h80 : W80 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL143 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h35) h63 (Seeds.swap_first h28))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t8543 ctx m h0 h7 h28 h35 h65 h67 h80 h97 h130)

theorem t8545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => t8542 ctx m h0 h7 h15 h28 h35 h66 h80 h97 h130)
    (fun h67 => t8544 ctx m h0 h7 h15 h28 h35 h67 h80 h97 h130)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t8546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => ctx.cL970 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h80))
    (fun h97 => t8545 ctx m h0 h7 h15 h28 h35 h80 h97 h130)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL745 (r852 m) h15 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h35)) h80 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t8547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h99 : W99 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL650 (r3984 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h42)) h120)
    (fun h121 => ctx.cL927 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h99)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL953 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h125 => ctx.cL12 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h161) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t8548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h80 : W80 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => ctx.cL321 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h99) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL520 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t8547 ctx m h0 h7 h28 h35 h42 h99 h130 h161)

theorem t8549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h99 : W99 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t8548 ctx m h0 h7 h16 h28 h35 h42 h80 h99 h130)
    (fun h43 => Seeds.unit59 (r468 m) (Seeds.swap_last h130) h43 h35 (Seeds.swap_last h7) (Seeds.swap_first h99))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t8550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => ctx.cL970 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h80))
    (fun h97 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t8549 ctx m h0 h7 h16 h28 h35 h80 h99 h130)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t8551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h130 : W130 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t8546 ctx m h0 h7 h15 h28 h35 h80 h130)
    (fun h16 => t8550 ctx m h0 h7 h16 h28 h35 h80 h130)
    (fun h17 => ctx.cL342 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h35) h0)

theorem L859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h130 : W130 m) : False :=
  t8551 ctx m h0 h7 h28 h35 h80 h130

theorem t8552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h66 : W66 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL62 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h15 => ctx.cL976 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h141 h28 (Seeds.swap_first h159) (Seeds.swap_last h98))
    (fun h16 => ctx.cL623 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h66) (Seeds.swap_last h16))
    (fun h17 => ctx.cL342 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h17) (Seeds.swap_last h0))

theorem t8553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => t8552 ctx m h0 h7 h28 h35 h66 h98 h121 h141 h159)
    (fun h67 => ctx.cL1041 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) h98 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h159) (Seeds.swap_last h141))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit59 (r586 m) h121 (Seeds.swap_last h98) h63 (Seeds.swap_last h42) (Seeds.swap_first h70))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t8554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.six8 (r1584 m) h98 h141 (Seeds.swap_last h28) (Seeds.swap_last h35) h156 (Seeds.swap_first h7))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => t8553 ctx m h0 h7 h28 h35 h42 h63 h98 h121 h141 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL64 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t8555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8554 ctx m h0 h7 h28 h35 h42 h63 h98 h121 h141)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL781 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h98) (Seeds.swap_first h65))

theorem t8556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL62 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h15 => Seeds.five36 (r246 m) (Seeds.swap_last h0) h98 h15 (Seeds.swap_last h161) (Seeds.swap_first h141))
    (fun h16 => ctx.cL685 (r782 m) (Seeds.swap_first h42) h28 h7 h16 (Seeds.swap_first h125) (Seeds.swap_last h98))
    (fun h17 => ctx.cL342 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h17) (Seeds.swap_last h0))

theorem t8557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.six8 (r1584 m) h98 h141 (Seeds.swap_last h28) (Seeds.swap_last h35) h156 (Seeds.swap_first h7))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t8556 ctx m h0 h7 h28 h35 h42 h98 h125 h141 h161)

theorem t8558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL957 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h121 => t8555 ctx m h0 h7 h28 h35 h42 h98 h121 h141)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => t8557 ctx m h0 h7 h28 h35 h42 h98 h125 h141)

theorem t8559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.six8 (r1584 m) h98 h141 (Seeds.swap_last h28) (Seeds.swap_last h35) h156 (Seeds.swap_first h7))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL246 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_first h141) (Seeds.swap_last h98))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.five36 (r246 m) (Seeds.swap_last h0) h98 h15 (Seeds.swap_last h161) (Seeds.swap_first h141))

theorem t8560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL62 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h15 => t8559 ctx m h0 h7 h15 h28 h35 h46 h98 h141)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL342 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h17) (Seeds.swap_last h0))

theorem t8561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch7 m
    (fun h42 => t8558 ctx m h0 h7 h28 h35 h42 h98 h141)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t8560 ctx m h0 h7 h28 h35 h46 h98 h141)
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h141 : W141 m) : False :=
  t8561 ctx m h0 h7 h28 h35 h98 h141

theorem t8562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) (h120 : W120 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.five0 (r1832 m) h129 (Seeds.swap_first h66) (Seeds.swap_first h159) (Seeds.swap_first h97))
    (fun h67 => ctx.cL897 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h120) (Seeds.swap_last h7) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL724 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h120) (Seeds.swap_first h42) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t8563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL4 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h159) (Seeds.swap_last h42) h7)
    (fun h97 => t8562 ctx m h0 h7 h28 h35 h42 h97 h120 h129 h159)
    (fun h98 => ctx.cL957 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t8564 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h120 : W120 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => t8563 ctx m h0 h7 h28 h35 h42 h120 h129 h141 h159)
    (fun h43 => Seeds.five3 (r4128 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h44 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL764 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h7) h159 (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t8565 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h120 : W120 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL3 (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h129 (Seeds.swap_first h0) (Seeds.swap_first h159))
    (fun h139 => ctx.cL12 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h129))
    (fun h140 => ctx.cL329 (r1592 m) (Seeds.swap_first h120) h129 h140 h159)
    (fun h141 => t8564 ctx m h0 h7 h28 h35 h120 h129 h141 h159)
    (fun h142 => ctx.cL20 (r1958 m) h142 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h143 => ctx.cL20 (r3392 m) h143 (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))

theorem t8566 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit6 (r1856 m) h181 h129 (Seeds.swap_first h159))
    (fun h182 => ctx.cL565 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last h28) (Seeds.swap_first h129) (Seeds.swap_last h35) h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h185 => ctx.cL143 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t8567 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_first h42))
    (fun h43 => Seeds.five3 (r4128 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h44 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t8566 ctx m h7 h28 h35 h46 h96 h121 h129 h159)
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t8568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h83 : W83 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.six7 (r1934 m) (Seeds.swap_first h121) (Seeds.swap_last h42) h0 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h66)) h63)
    (fun h67 => ctx.cK69 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_first h67) h184 h98 (Seeds.swap_last h83))
    (fun h68 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL231 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h28))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t8569 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL143 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_last h63) (Seeds.swap_first h28) (Seeds.swap_first h15) (Seeds.swap_first h35))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit60 (r629 m) h81 h129 (Seeds.swap_first h159))
    (fun h82 => ctx.cL16 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_first h28))
    (fun h83 => t8568 ctx m h0 h7 h15 h28 h35 h42 h63 h83 h98 h121 h129 h159 h184)

theorem t8570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t8569 ctx m h0 h7 h15 h28 h35 h42 h63 h98 h121 h129 h159 h184)
    (fun h43 => Seeds.five3 (r4128 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h44 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit60 (r603 m) h46 h121 (Seeds.swap_first h184))
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem t8571 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL365 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => t8570 ctx m h0 h7 h15 h28 h35 h63 h98 h121 h129 h159 h184)
    (fun h16 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h17 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)

theorem t8572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit6 (r1856 m) h181 h129 (Seeds.swap_first h159))
    (fun h182 => ctx.cL565 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h159 (Seeds.swap_last h28) (Seeds.swap_first h129) (Seeds.swap_last h35) h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => t8571 ctx m h0 h7 h28 h35 h63 h98 h121 h129 h159 h184)
    (fun h185 => ctx.cL274 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h28) (Seeds.swap_first h98) (Seeds.swap_first h7))

theorem t8573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8572 ctx m h0 h7 h28 h35 h63 h98 h121 h129 h159)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL93 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h28) (Seeds.swap_last h0) h65)

theorem t8574 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h121 : W121 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => t8567 ctx m h7 h28 h35 h96 h121 h129 h159)
    (fun h97 => Seeds.unit66 (r1879 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h159)) h121)
    (fun h98 => t8573 ctx m h0 h7 h28 h35 h98 h121 h129 h159)
    (fun h99 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t8575 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h129 : W129 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => t8565 ctx m h0 h7 h28 h35 h120 h129 h159)
    (fun h121 => t8574 ctx m h0 h7 h28 h35 h121 h129 h159)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem L1021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h129 : W129 m) (h159 : W159 m) : False :=
  t8575 ctx m h0 h7 h28 h35 h129 h159

theorem t8576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 h159)
    (fun h127 => ctx.cL20 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h159 h141)
    (fun h128 => ctx.cL342 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_first h141) (Seeds.swap_last h128))
    (fun h129 => L1021 ctx m h0 h7 h28 h35 h129 h159)
    (fun h130 => Seeds.five2 (r4008 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h35) (Seeds.swap_last h159) (Seeds.swap_last h141))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h141 : W141 m) (h159 : W159 m) : False :=
  t8576 ctx m h0 h7 h28 h35 h141 h159

theorem t8577 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL970 (r1130 m) (Seeds.swap_last h28) h156 h44 (Seeds.swap_first h129) (Seeds.swap_first h65))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL32 (r126 m) h7 h0 (Seeds.swap_first h65) h44 h129 (Seeds.swap_last h158))
    (fun h159 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h160 => Seeds.five3 (r3422 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h129))
    (fun h161 => ctx.cL606 m h0 h7 h28 h44 h65 h161)

theorem L826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h129 : W129 m) : False :=
  t8577 ctx m h0 h7 h28 h44 h65 h129

theorem t8578 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h101 : W101 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => ctx.cL966 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_first h125) h44 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h101))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL36 (r2552 m) h125 (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem L852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h101 : W101 m) (h125 : W125 m) : False :=
  t8578 ctx m h0 h7 h28 h44 h101 h125

theorem t8579 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h125 : W125 m) (h126 : W126 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL748 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_last h156) (Seeds.swap_first h14) h28 (Seeds.swap_first h125))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL857 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h160) (Seeds.swap_first h14) h7 h28)
    (fun h161 => Seeds.unit80 (r2182 m) h126 (Seeds.swap_last (Seeds.swap_first h161)) h14 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h28) (Seeds.swap_first h61))

theorem t8580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h125 : W125 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => t8579 ctx m h7 h14 h28 h46 h61 h125 h126 h139 h180)
    (fun h127 => ctx.cL6 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h127) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8581 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => ctx.cL806 (r2462 m) (Seeds.swap_first h180) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h139 => t8580 ctx m h0 h7 h14 h28 h46 h61 h125 h139 h180)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL616 (r126 m) h7 h0 h61 h28 h46 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8582 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h128 : W128 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => ctx.cL510 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h61 h180 h46 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h100 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t8583 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h125 : W125 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => t8582 ctx m h0 h7 h15 h28 h46 h61 h128 h180)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL858 (r852 m) h15 (Seeds.swap_first h0) (Seeds.swap_first h7) h130 h125 h46)
    (fun h131 => Seeds.unit6 (r3446 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h131)))

theorem t8584 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r616 m) h15 h156 h180)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL592 (r722 m) (Seeds.swap_first h0) h15 h46 h125 h160)
    (fun h161 => t8583 ctx m h0 h7 h15 h28 h46 h61 h125 h161 h180)

theorem t8585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8581 ctx m h0 h7 h14 h28 h46 h61 h125 h180)
    (fun h15 => t8584 ctx m h0 h7 h15 h28 h46 h61 h125 h180)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.unit92 (r2087 m) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last h46) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h17))

theorem t8586 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8585 ctx m h0 h7 h28 h46 h61 h125 h180)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h125 : W125 m) (h180 : W180 m) : False :=
  t8586 ctx m h0 h7 h28 h46 h125 h180

theorem t8587 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six35 (r3734 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h15) h28 h7 (Seeds.swap_first h32) (Seeds.swap_last h66) (Seeds.swap_last h79))
    (fun h80 => ctx.cL781 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h7) (Seeds.swap_first h28))
    (fun h81 => ctx.cL685 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h182) h0 h47)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8588 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t8587 ctx m h0 h7 h15 h28 h32 h47 h65 h66 h96 h182)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => ctx.cL342 (r1980 m) h182 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t8589 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch23 m
    (fun h138 => ctx.cL80 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h7) h138 h96 (Seeds.swap_first h69))
    (fun h139 => Seeds.unit100 (r2395 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h96)) h65 h16)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL108 m h0 h7 h28 h32 h47 h65 h80 h141)
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8590 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h80 : W80 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL520 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h47) (Seeds.swap_last h66) (Seeds.swap_first h80) (Seeds.swap_first h182) h7)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit0 (r480 m) h32 h68)
    (fun h69 => t8589 ctx m h0 h7 h16 h28 h32 h47 h65 h69 h80 h96)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL114 m h0 h7 h28 h32 h47 h71)

theorem t8591 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL249 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h47) (Seeds.swap_last h96) (Seeds.swap_last h79) h28 h7)
    (fun h80 => t8590 ctx m h0 h7 h16 h28 h32 h47 h65 h80 h96 h182)
    (fun h81 => ctx.cL685 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h182) h0 h47)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t8588 ctx m h0 h7 h15 h28 h32 h47 h65 h96 h182)
    (fun h16 => t8591 ctx m h0 h7 h16 h28 h32 h47 h65 h96 h182)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t8593 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL218 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_first h47) (Seeds.swap_last h0) (Seeds.swap_first h63) h7)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t8592 ctx m h0 h7 h28 h32 h47 h65 h96 h182)

theorem t8594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h96 : W96 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => ctx.cL471 (r1260 m) h158 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h47)) h120 (Seeds.swap_last (Seeds.swap_first h0)) h7)
    (fun h121 => Seeds.six28 (r170 m) h121 h96 (Seeds.swap_first h28) (Seeds.swap_last h182) (Seeds.swap_last h7) h47)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.five2 (r3024 m) (Seeds.swap_first h124) (Seeds.swap_first h28) (Seeds.swap_last h158) (Seeds.swap_last h182))
    (fun h125 => ctx.cL978 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h158) (Seeds.swap_last h7) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r1130 m) (Seeds.swap_last h28) h156 (Seeds.swap_last h47) (Seeds.swap_first h96))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t8594 ctx m h0 h7 h28 h33 h47 h96 h158 h182)
    (fun h159 => ctx.cL916 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h47) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h160 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8596 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h96 : W96 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t8593 ctx m h0 h7 h28 h32 h47 h96 h182)
    (fun h33 => t8595 ctx m h0 h7 h28 h33 h47 h96 h182)
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L1003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h96 : W96 m) (h182 : W182 m) : False :=
  t8596 ctx m h0 h7 h28 h47 h96 h182

theorem t8597 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL737 m h0 h7 h16 h28 h65 h126)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit107 (r1410 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) h16 h28 h129)
    (fun h130 => ctx.cL394 m h0 h7 h28 h65 h130 h184)
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t8598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => t8597 ctx m h0 h7 h16 h28 h65 h67 h81 h184)
    (fun h17 => ctx.cL644 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h7)) h17)

theorem t8599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit6 (r326 m) (Seeds.swap_last h67) (Seeds.swap_last h80) (Seeds.swap_last h184))
    (fun h81 => t8598 ctx m h0 h7 h28 h65 h67 h81 h184)
    (fun h82 => ctx.cL612 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last (Seeds.swap_first h65)) h67 (Seeds.swap_first h184) (Seeds.swap_first h28))
    (fun h83 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem L929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h184 : W184 m) : False :=
  t8599 ctx m h0 h7 h28 h65 h67 h184

theorem t8600 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1046 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h127))
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL491 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last h161) (Seeds.swap_first h96) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h130 => Seeds.unit74 (r1423 m) (Seeds.swap_first h161) (Seeds.swap_first h125) (Seeds.swap_first h130) h63)
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t8601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL717 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_first h66))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL899 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) h66)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => t8600 ctx m h0 h7 h28 h63 h66 h96 h125 h161 h184)

theorem t8602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL377 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h66)) h0)
    (fun h80 => ctx.cL509 (r1478 m) (Seeds.swap_first h66) h63 h0 h80 (Seeds.swap_first h185) (Seeds.swap_last h96) (Seeds.swap_first h28))
    (fun h81 => ctx.cL249 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) h185 (Seeds.swap_last (Seeds.swap_first h125)) h96 (Seeds.swap_first h28))
    (fun h82 => ctx.cL500 (r1520 m) (Seeds.swap_last (Seeds.swap_first h66)) h82 h0 (Seeds.swap_last h125) (Seeds.swap_last h96))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t8603 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r152 m) h66 h96 h180)
    (fun h181 => ctx.cL20 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h181))
    (fun h182 => ctx.cL536 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) h182 (Seeds.swap_last h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => t8601 ctx m h0 h7 h28 h63 h66 h96 h125 h184)
    (fun h185 => t8602 ctx m h0 h7 h28 h63 h66 h96 h125 h185)

theorem t8604 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8603 ctx m h0 h7 h28 h63 h66 h96 h125)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) : False :=
  t8604 ctx m h0 h7 h28 h66 h96 h125

theorem t8605 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h125 : W125 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL536 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h158) (Seeds.swap_last h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h43 => ctx.cL331 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_first h158) (Seeds.swap_last h7) (Seeds.swap_last h43))
    (fun h44 => ctx.cL247 (r3672 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h83) (Seeds.swap_last h67) (Seeds.swap_last h7) h63)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit66 (r267 m) h46 h184 (Seeds.swap_last h125) h28)
    (fun h47 => ctx.cL281 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47))

theorem t8606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit6 (r326 m) (Seeds.swap_last h67) (Seeds.swap_last h80) (Seeds.swap_last h184))
    (fun h81 => ctx.cL73 (r126 m) h7 h0 h81 h67 (Seeds.swap_last (Seeds.swap_first h125)) h184)
    (fun h82 => ctx.cL597 m h0 h7 h28 h82 h184)
    (fun h83 => t8605 ctx m h0 h7 h28 h63 h67 h83 h125 h158 h184)

theorem t8607 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL715 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) h184 (Seeds.swap_last h0) (Seeds.swap_first h67) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t8606 ctx m h0 h7 h28 h63 h67 h125 h158 h184)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL539 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_first h67))

theorem t8608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t8607 ctx m h0 h7 h28 h63 h67 h125 h184)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h125 : W125 m) (h184 : W184 m) : False :=
  t8608 ctx m h0 h7 h28 h67 h125 h184

theorem t8609 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h68 : W68 m) (h125 : W125 m) (h128 : W128 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => Seeds.five34 (r1442 m) (Seeds.swap_first h15) h63 h128 (Seeds.swap_last h125) (Seeds.swap_first h161))
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => ctx.cL516 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) (Seeds.swap_last h17))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1008 ctx, L811 ctx, L859 ctx, L842 ctx, L1021 ctx, L961 ctx, L826 ctx, L852 ctx, L965 ctx, L1003 ctx, L929 ctx, L878 ctx, L774 ctx, t8609 ctx⟩

end SevenDirections.Checked.B109
