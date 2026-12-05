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
import FourLabels29
import FourLabels30
import FourLabels31
import FourLabels32
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 115. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B114

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL136 : ∀ m : Model G, W0 m → W7 m → W25 m → W43 m → W64 m → W138 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL111 : ∀ m : Model G, W0 m → W7 m → W32 m → W47 m → W121 m → W131 m → False
  cL238 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W129 m → W159 m → False
  cL153 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W66 m → W82 m → W96 m → False
  cL200 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W65 m → W120 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL500 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W121 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL540 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W185 m → False
  cL439 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W65 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL379 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W126 m → False
  cL424 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W120 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL357 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W122 m → W160 m → False
  cL376 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W121 m → W142 m → False
  cL315 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W156 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL440 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W65 m → W160 m → False
  cL708 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W100 m → W121 m → False
  cL711 : ∀ m : Model G, W0 m → W7 m → W27 m → W66 m → W82 m → W161 m → False
  cL394 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W130 m → W184 m → False
  cL600 : ∀ m : Model G, W0 m → W7 m → W32 m → W123 m → W140 m → W185 m → False
  cL343 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W69 m → W82 m → False
  cL609 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W123 m → False
  cL377 : ∀ m : Model G, W0 m → W8 m → W29 m → W67 m → W124 m → W185 m → False
  cL327 : ∀ m : Model G, W0 m → W8 m → W29 m → W98 m → W124 m → W185 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL515 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W45 m → W65 m → W156 m → False
  cL397 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W120 m → W140 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False
  cL410 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W66 m → W184 m → False
  cL635 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W96 m → W129 m → False
  cL656 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W98 m → W122 m → False
  cL706 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W67 m → W121 m → W185 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL913 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W142 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL967 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W122 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL954 : ∀ m : Model G, W0 m → W7 m → W34 m → W126 m → W180 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL988 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W47 m → False
  cL719 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W126 m → False
  cL1046 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W67 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL1020 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W140 m → W180 m → False
  cL889 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W140 m → W183 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL857 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W66 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL843 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W139 m → W160 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL831 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W124 m → W129 m → False
  cL947 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W82 m → W138 m → False
  cL899 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → W183 m → False
  cL772 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W161 m → False
  cL888 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W80 m → False
  cL1047 : ∀ m : Model G, W0 m → W7 m → W27 m → W42 m → W65 m → W67 m → False
  cL979 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W66 m → W160 m → False
  cL745 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W129 m → W185 m → False
  cL811 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W141 m → W184 m → False
  cL878 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W96 m → W125 m → False
  cL774 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → W184 m → False
  cL780 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W125 m → W184 m → False
  cL1024 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W120 m → W131 m → False
  cL763 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W183 m → False
  cL956 : ∀ m : Model G, W0 m → W8 m → W16 m → W63 m → W101 m → W121 m → False
  ct8912 : ∀ m : Model G, W0 m → W8 m → W13 m → W29 m → W35 m → W47 m → W126 m → W140 m → W183 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL741 : ∀ m : Model G, W0 m → W8 m → W35 m → W47 m → W126 m → W183 m → False
  cL915 : ∀ m : Model G, W0 m → W8 m → W35 m → W80 m → W138 m → W157 m → False
  cL801 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → W101 m → False
  cL880 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W69 m → False
  cL758 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W124 m → False
  cL933 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W65 m → W81 m → False
  cL727 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W65 m → W124 m → False
  cL946 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W67 m → W161 m → False
  cL1007 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W82 m → W139 m → False
  cL800 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W45 m → W65 m → W98 m → False
  cL787 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W45 m → W65 m → W127 m → False
  cL958 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W81 m → W126 m → W139 m → False
  cL791 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W83 m → W158 m → False
  cL1043 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W98 m → W120 m → False
  cL1034 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W65 m → W70 m → False
  cL799 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W69 m → W79 m → W130 m → False
  cL923 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W82 m → W141 m → W156 m → False
  cL750 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W129 m → W140 m → False
  cL751 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W130 m → W140 m → False
  ct8983 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W65 m → W66 m → W130 m → W184 m → False

theorem t8913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL11 (r920 m) (Seeds.swap_last h126) h139 (Seeds.swap_first h8) h183)
    (fun h140 => ctx.ct8912 m h0 h8 h13 h29 h35 h47 h126 h140 h183)
    (fun h141 => Seeds.unit6 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h13) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => ctx.cL238 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h142 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h29))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h141 : W141 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL47 (r992 m) h121 h126 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) h183)
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL343 (r722 m) (Seeds.swap_first h0) h16 h8 (Seeds.swap_last h35) h123 h141)
    (fun h124 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t8915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL11 (r920 m) (Seeds.swap_last h126) h139 (Seeds.swap_first h8) h183)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t8914 ctx m h0 h8 h16 h35 h47 h126 h141 h183)
    (fun h142 => ctx.cL238 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h142 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h29))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t8916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t8913 ctx m h0 h8 h13 h29 h35 h47 h126 h183)
    (fun h14 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t8915 ctx m h0 h8 h16 h29 h35 h47 h126 h183)
    (fun h17 => ctx.cL20 (r2882 m) (Seeds.swap_first h8) h47 h17)

theorem t8917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h183 : W183 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five2 (r414 m) (Seeds.swap_last h25) (Seeds.swap_last h8) h47 h35)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))
    (fun h28 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))
    (fun h29 => t8916 ctx m h0 h8 h29 h35 h47 h126 h183)

theorem L741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h47 : W47 m) (h126 : W126 m) (h183 : W183 m) : False :=
  t8917 ctx m h0 h8 h35 h47 h126 h183

theorem t8918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h35 : W35 m) (h80 : W80 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL715 (r2 m) h0 h13 h8 h35 h25 h80)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL708 (r194 m) (Seeds.swap_last h13) h80 (Seeds.swap_last h8) (Seeds.swap_first h35) h27 (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => ctx.cL804 (r2 m) h0 h13 h8 h35 h29 h80)

theorem t8919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h80 : W80 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t8918 ctx m h0 h8 h13 h35 h80 h138 h157)
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL448 (r722 m) (Seeds.swap_first h0) h16 h8 (Seeds.swap_last h35) h157)
    (fun h17 => ctx.cL74 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_first h35) (Seeds.swap_last h8) h0)

theorem L915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h80 : W80 m) (h138 : W138 m) (h157 : W157 m) : False :=
  t8919 ctx m h0 h8 h35 h80 h138 h157

theorem t8920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h125 : W125 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL843 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 h158 (Seeds.swap_first h31) h138 h14)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => ctx.cL377 (r506 m) (Seeds.swap_last h14) (Seeds.swap_last h79) h45 h0 (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL498 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h158 h7 (Seeds.swap_last h101))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL200 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_last h27) h7 (Seeds.swap_first h124) h31 h101)
    (fun h125 => t8920 ctx m h0 h7 h14 h27 h31 h45 h79 h125 h158)

theorem t8922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h101 : W101 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8921 ctx m h0 h7 h14 h27 h31 h45 h79 h101 h158)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => ctx.cL270 (r2174 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h101)) h45 (Seeds.swap_first h82))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t8923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h101 : W101 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t8922 ctx m h0 h7 h14 h27 h31 h45 h101 h158)
    (fun h159 => ctx.cL20 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) h31)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem L801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h101 : W101 m) : False :=
  t8923 ctx m h0 h7 h14 h27 h31 h45 h101

theorem t8924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h69 : W69 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL539 m h0 h7 h14 h27 h34 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem L880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h69 : W69 m) : False :=
  t8924 ctx m h0 h7 h14 h27 h34 h65 h69

theorem t8925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL539 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL780 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h161) (Seeds.swap_first h0) (Seeds.swap_last h34))

theorem t8926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL539 m h0 h7 h14 h27 h34 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t8925 ctx m h0 h7 h14 h27 h34 h65 h81 h124)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL780 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h83) (Seeds.swap_last h0) (Seeds.swap_last h14))

theorem L758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h65 : W65 m) (h124 : W124 m) : False :=
  t8926 ctx m h0 h7 h14 h27 h34 h65 h124

theorem t8927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => ctx.cL659 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) h27 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit6 (r1232 m) h140 h120 (Seeds.swap_first h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.six85 (r1140 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h27) h7 (Seeds.swap_last h184) (Seeds.swap_last h120) (Seeds.swap_first h42))
    (fun h185 => ctx.cL659 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h14 (Seeds.swap_last h185))

theorem t8928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL592 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_last h27) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h140 => t8927 ctx m h0 h7 h14 h27 h35 h42 h65 h81 h120 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) : False :=
  branch20 m
    (fun h120 => t8928 ctx m h0 h7 h14 h27 h35 h42 h65 h81 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h81 : W81 m) : False :=
  branch7 m
    (fun h42 => t8929 ctx m h0 h7 h14 h27 h35 h42 h65 h81)
    (fun h43 => ctx.cL899 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h7 h43 (Seeds.swap_first h81))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h81 : W81 m) : False :=
  t8930 ctx m h0 h7 h14 h27 h35 h65 h81

theorem t8931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL774 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h79) (Seeds.swap_last h0) (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => L933 ctx m h0 h7 h14 h27 h35 h65 h81)
    (fun h82 => ctx.cL143 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h45 h65 h82)
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => ctx.cL763 (r482 m) h14 (Seeds.swap_last h43) (Seeds.swap_first h35) h7 h27 h124)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t8931 ctx m h0 h7 h14 h27 h35 h45 h65 h124)
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem L727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h124 : W124 m) : False :=
  t8932 ctx m h0 h7 h14 h27 h35 h65 h124

theorem t8933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r128 m) h7 (Seeds.swap_last h14) h67 h27 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL956 (r2664 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h64) (Seeds.swap_first h14))
    (fun h130 => Seeds.unit60 (r624 m) h64 h130 h161)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit66 (r735 m) (Seeds.swap_first h161) h62 h67 (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => t8933 ctx m h0 h7 h14 h27 h35 h64 h67 h161)
    (fun h65 => ctx.cL1046 m h0 h7 h14 h27 h65 h67)

theorem L946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h67 : W67 m) (h161 : W161 m) : False :=
  t8934 ctx m h0 h7 h14 h27 h35 h67 h161

theorem t8935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.five40 (r564 m) (Seeds.swap_last h42) (Seeds.swap_first h82) h14 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL711 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h82) h0 h27 (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL10 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h139)) h61 h0)
    (fun h185 => ctx.cL555 (r84 m) (Seeds.swap_last h42) h14 h7 h27 (Seeds.swap_first h185))

theorem t8936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h82 : W82 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8935 ctx m h0 h7 h14 h27 h42 h61 h82 h124 h139)
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL500 (r84 m) (Seeds.swap_last h42) h14 h27 (Seeds.swap_first h64) (Seeds.swap_last h139))
    (fun h65 => ctx.cL1024 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t8937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL592 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_last h27) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t8936 ctx m h0 h7 h14 h27 h35 h42 h82 h124 h139)
    (fun h125 => ctx.cL753 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_first h125))

theorem t8938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h82 : W82 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL748 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) (Seeds.swap_first h82) h0 h27)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t8937 ctx m h0 h7 h14 h27 h35 h42 h82 h139)

theorem L1007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h82 : W82 m) (h139 : W139 m) : False :=
  t8938 ctx m h0 h7 h14 h27 h42 h82 h139

theorem t8939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL429 (r896 m) (Seeds.swap_last h120) h140 (Seeds.swap_first h0) (Seeds.swap_first h14) h180 (Seeds.swap_first h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => ctx.cL706 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h45 h65 h82)
    (fun h83 => ctx.cL357 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h180) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t8940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => t8939 ctx m h0 h7 h14 h27 h45 h65 h98 h120 h140 h180)
    (fun h181 => ctx.cL143 (r1886 m) (Seeds.swap_last h181) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h185 => ctx.cL973 (r1008 m) (Seeds.swap_last h27) h120 h7 h98 (Seeds.swap_last h185))

theorem t8941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t8940 ctx m h0 h7 h14 h27 h45 h65 h98 h120 h140)
    (fun h141 => ctx.cL853 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141) h65 h98)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8942 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL774 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h79) (Seeds.swap_last h0) (Seeds.swap_last h14))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => ctx.cL711 (r314 m) (Seeds.swap_last h31) h98 (Seeds.swap_first h27) h14 (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h83 => ctx.cL780 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h83) (Seeds.swap_last h0) (Seeds.swap_last h14))

theorem t8943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8942 ctx m h0 h7 h14 h27 h31 h45 h65 h98 h124)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => L758 ctx m h0 h7 h14 h27 h34 h65 h124)
    (fun h35 => L727 ctx m h0 h7 h14 h27 h35 h65 h124)

theorem t8944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) : False :=
  branch20 m
    (fun h120 => t8941 ctx m h0 h7 h14 h27 h45 h65 h98 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t8943 ctx m h0 h7 h14 h27 h45 h65 h98 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h98 : W98 m) : False :=
  t8944 ctx m h0 h7 h14 h27 h45 h65 h98

theorem t8945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL281 m h0 h7 h14 h27 h65 h158)
    (fun h159 => ctx.cL520 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h159 (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h65))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL440 (r872 m) h120 h127 h140 (Seeds.swap_first h7) h161 (Seeds.swap_first h79))

theorem t8946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8945 ctx m h0 h7 h14 h27 h45 h65 h79 h120 h127 h140)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h82 => ctx.cL706 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h45 h65 h82)
    (fun h83 => ctx.cL238 (r872 m) h120 h127 (Seeds.swap_first h7) (Seeds.swap_first h14) (Seeds.swap_last h65) (Seeds.swap_last h83))

theorem t8947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => t8946 ctx m h0 h7 h14 h27 h45 h65 h120 h127 h140)
    (fun h141 => ctx.cL988 (r872 m) h120 h127 (Seeds.swap_first h0) h141 (Seeds.swap_first h7) (Seeds.swap_first h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t8948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL281 m h0 h7 h14 h27 h65 h158)
    (fun h159 => ctx.cL878 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h159) (Seeds.swap_first h45) (Seeds.swap_first h0))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL342 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h161) (Seeds.swap_first h127))

theorem t8949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t8947 ctx m h0 h7 h14 h27 h45 h65 h120 h127)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t8948 ctx m h0 h7 h14 h27 h45 h65 h124 h127)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h127 : W127 m) : False :=
  t8949 ctx m h0 h7 h14 h27 h45 h65 h127

theorem t8950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1047 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 (Seeds.swap_first h42) h124 h126)
    (fun h43 => ctx.cL717 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h43 h81)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL379 m h0 h7 h14 h27 h46 h126)
    (fun h47 => ctx.cL719 m h0 h7 h14 h27 h47 h126)

theorem t8951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h81 : W81 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8950 ctx m h0 h7 h14 h27 h31 h81 h124 h126)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL1046 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h124 h126)
    (fun h35 => ctx.cL948 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h126 h7)

theorem t8952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t8951 ctx m h0 h7 h14 h27 h81 h124 h126)
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem L958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) : False :=
  t8952 ctx m h0 h7 h14 h27 h81 h126 h139

theorem t8953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h83 : W83 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.six5 (r1160 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h28) (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h42) (Seeds.swap_last h158))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL831 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h99) h83)
    (fun h100 => ctx.cL832 m h0 h7 h14 h28 h83 h100)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h83 : W83 m) (h158 : W158 m) : False :=
  t8953 ctx m h0 h7 h14 h28 h42 h83 h158

theorem t8954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL753 (r1118 m) h139 (Seeds.swap_last h120) h156 h129 (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL913 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h120) (Seeds.swap_first h43) (Seeds.swap_first h129))
    (fun h160 => ctx.cL857 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h161 => ctx.cL947 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) h161 (Seeds.swap_last h120) (Seeds.swap_last h0))

theorem t8955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL540 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_last h66) (Seeds.swap_last h43) h14 h120)
    (fun h67 => ctx.cL954 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_first h43) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL424 m h0 h7 h14 h28 h69 h120)
    (fun h70 => Seeds.five40 (r416 m) (Seeds.swap_last h98) (Seeds.swap_first h28) (Seeds.swap_last h43) h70 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h71 => ctx.cK69 (r26 m) (Seeds.swap_last h0) h31 h14 h71 h130)

theorem t8956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8955 ctx m h0 h7 h14 h28 h31 h43 h98 h120 h130)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL153 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) h130 (Seeds.swap_last h28) (Seeds.swap_first h43) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit52 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_first h43) (Seeds.swap_last h98) h34)
    (fun h35 => ctx.cL609 (r870 m) h120 (Seeds.swap_first h0) h130 (Seeds.swap_last h28) (Seeds.swap_last h35) (Seeds.swap_last h65))

theorem t8957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL397 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h28 (Seeds.swap_last (Seeds.swap_first h120)) h130)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL979 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h28) (Seeds.swap_first h63) h14 (Seeds.swap_last h120))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t8956 ctx m h0 h7 h14 h28 h43 h65 h98 h120 h130 h139)

theorem t8958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL900 (r872 m) h120 h127 (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_first h98))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t8954 ctx m h0 h7 h28 h43 h98 h120 h129 h139)
    (fun h130 => t8957 ctx m h0 h7 h14 h28 h43 h98 h120 h130 h139)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL263 (r26 m) (Seeds.swap_last h0) h31 h28 h43 (Seeds.swap_first h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL745 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h28) h33 (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h34 => Seeds.unit52 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_first h43) (Seeds.swap_last h98) h34)
    (fun h35 => ctx.cL240 (r1592 m) (Seeds.swap_first h120) h129 h140 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h35) (Seeds.swap_first h43))

theorem t8960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL900 (r872 m) h120 h127 (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_first h98))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t8959 ctx m h0 h14 h28 h43 h98 h120 h129 h140)
    (fun h130 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t8961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t8958 ctx m h0 h7 h14 h28 h43 h98 h120 h139)
    (fun h140 => t8960 ctx m h0 h7 h14 h28 h43 h98 h120 h140)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L1043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h98 : W98 m) (h120 : W120 m) : False :=
  t8961 ctx m h0 h7 h14 h28 h43 h98 h120

theorem t8962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => ctx.cL927 (r26 m) (Seeds.swap_last h0) h31 h14 h70 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL881 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h160 => ctx.cL121 (r4082 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h31) (Seeds.swap_last h7))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t8963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL888 (r26 m) (Seeds.swap_last h0) h31 h14 h70 h65 h97)
    (fun h98 => t8962 ctx m h0 h7 h14 h28 h31 h47 h70 h81 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL126 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 (Seeds.swap_last h28) (Seeds.swap_first h47) (Seeds.swap_first h81) h7)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL715 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h79 h31)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t8963 ctx m h0 h7 h14 h28 h31 h47 h65 h70 h81)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t8965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8964 ctx m h0 h7 h14 h28 h31 h47 h65 h70)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL143 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h70 h47 h33)
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L1034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h70 : W70 m) : False :=
  t8965 ctx m h0 h7 h14 h28 h47 h65 h70

theorem t8966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.six86 (r26 m) h29 h130 (Seeds.swap_first h69) h184 h121 h157)
    (fun h158 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL853 (r3128 m) (Seeds.swap_first h64) (Seeds.swap_first h79) (Seeds.swap_last h160) h69 h0)
    (fun h161 => Seeds.unit60 (r624 m) h64 h130 h161)

theorem t8967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL111 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h120) (Seeds.swap_first h0))
    (fun h121 => t8966 ctx m h0 h29 h64 h69 h79 h121 h130 h184)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t8968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL20 (r2474 m) (Seeds.swap_last (Seeds.swap_first h69)) h183 h79)
    (fun h184 => t8967 ctx m h0 h7 h14 h29 h64 h69 h79 h130 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t8969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL439 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h79 (Seeds.swap_first h29))
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t8968 ctx m h0 h7 h14 h29 h64 h69 h79 h130)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h69 : W69 m) (h79 : W79 m) (h130 : W130 m) : False :=
  t8969 ctx m h0 h7 h14 h29 h69 h79 h130

theorem t8970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h82 : W82 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cK69 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_first h141))
    (fun h43 => Seeds.unit52 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL811 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h45)) h0 (Seeds.swap_first h29))
    (fun h46 => ctx.cL16 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46 (Seeds.swap_first h29))
    (fun h47 => ctx.cL772 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_last h141) (Seeds.swap_last h156) (Seeds.swap_first h29))

theorem L923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h82 : W82 m) (h141 : W141 m) (h156 : W156 m) : False :=
  t8970 ctx m h0 h7 h14 h29 h82 h141 h156

theorem t8971 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL394 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h140 (Seeds.swap_first h29) h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL600 (r168 m) (Seeds.swap_last h7) h62 (Seeds.swap_last h14) (Seeds.swap_first h122) (Seeds.swap_last h182) (Seeds.swap_last h160))
    (fun h161 => ctx.cL635 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) h161 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h140) (Seeds.swap_first h81) (Seeds.swap_first h129))

theorem t8972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t8971 ctx m h7 h14 h29 h62 h81 h122 h129 h140 h182)
    (fun h183 => ctx.cL889 m h0 h7 h14 h122 h140 h183)
    (fun h184 => ctx.cL20 (r1112 m) h122 (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h185 => ctx.cL967 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL327 (r128 m) h7 (Seeds.swap_last h14) h83 h96 h140 (Seeds.swap_first h160))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit111 (r2783 m) h29 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)) h98 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit66 (r3 m) h100 h140 h122 h29)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t8974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t8973 ctx m h0 h7 h14 h29 h83 h122 h129 h140 h160)
    (fun h161 => ctx.cL656 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) h161 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h140) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h83 : W83 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t8974 ctx m h0 h7 h14 h29 h33 h83 h122 h129 h140)
    (fun h34 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t8976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t8972 ctx m h0 h7 h14 h29 h62 h81 h122 h129 h140)
    (fun h82 => ctx.cL764 (r168 m) (Seeds.swap_last h7) h62 h82 (Seeds.swap_last h14) (Seeds.swap_first h122) h129)
    (fun h83 => t8975 ctx m h0 h7 h14 h29 h83 h122 h129 h140)

theorem t8977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t8976 ctx m h0 h7 h14 h29 h62 h122 h129 h140)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h122 : W122 m) (h129 : W129 m) (h140 : W140 m) : False :=
  t8977 ctx m h0 h7 h14 h29 h122 h129 h140

theorem t8978 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h71 : W71 m) (h130 : W130 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cK69 (r26 m) (Seeds.swap_last h0) h31 h14 h71 h130)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL376 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h7 h71 (Seeds.swap_last h62))
    (fun h34 => ctx.cL315 (r126 m) h7 h0 h62 h71 h34 h181)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t8979 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h130 : W130 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.five0 (r440 m) (Seeds.swap_last h66) h0 (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h122))
    (fun h67 => ctx.cL136 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h181) (Seeds.swap_last h7) (Seeds.swap_first h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL515 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h69 (Seeds.swap_first h29) h181)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => t8978 ctx m h0 h7 h14 h29 h62 h71 h130 h160 h181)

theorem t8980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h130 : W130 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => ctx.cL565 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h181) (Seeds.swap_last h7))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t8979 ctx m h0 h7 h14 h29 h62 h122 h130 h160 h181)
    (fun h161 => ctx.cL20 (r3056 m) (Seeds.swap_last (Seeds.swap_first h122)) h161 h130)

theorem t8981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1020 m h0 h7 h14 h29 h140 h180)
    (fun h181 => t8980 ctx m h0 h7 h14 h29 h62 h122 h130 h140 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL889 m h0 h7 h14 h122 h140 h183)
    (fun h184 => ctx.cL20 (r1112 m) h122 (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h185 => ctx.cL967 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t8982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h122 : W122 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t8981 ctx m h0 h7 h14 h29 h62 h122 h130 h140)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h122 : W122 m) (h130 : W130 m) (h140 : W140 m) : False :=
  t8982 ctx m h0 h7 h14 h29 h122 h130 h140

theorem t8983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL439 m h0 h7 h14 h26 h31 h65)
    (fun h27 => Seeds.unit82 (r4831 m) h14 h31 (Seeds.swap_first h0) h130 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h27))
    (fun h28 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h29 => ctx.cL410 m h0 h7 h14 h29 h31 h66 h184)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L741 ctx, L915 ctx, L801 ctx, L880 ctx, L758 ctx, L933 ctx, L727 ctx, L946 ctx, L1007 ctx, L800 ctx, L787 ctx, L958 ctx, L791 ctx, L1043 ctx, L1034 ctx, L799 ctx, L923 ctx, L750 ctx, L751 ctx, t8983 ctx⟩

end SevenDirections.Checked.B114
