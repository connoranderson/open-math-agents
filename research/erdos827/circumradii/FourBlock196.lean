import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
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

/-! Conditional deductions for the seven-point chord proof, block 197. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B196

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL518 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W142 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL452 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W80 m → False
  cL454 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W65 m → W182 m → False
  cL689 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W83 m → W182 m → False
  cL508 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W45 m → W122 m → W138 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL779 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W80 m → W123 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL1122 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → False
  cL1102 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W42 m → False
  cL1160 : ∀ m : Model G, W0 m → W7 m → W29 m → W130 m → W141 m → W160 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1448 : ∀ m : Model G, W0 m → W7 m → W26 m → W138 m → W156 m → False
  cL1371 : ∀ m : Model G, W0 m → W8 m → W47 m → W71 m → W138 m → False
  cL1394 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W69 m → W157 m → False
  cL1264 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W83 m → W160 m → False
  cL1534 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W67 m → W81 m → W129 m → False
  cL1561 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W69 m → W79 m → W126 m → False
  cL1658 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W120 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1705 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W161 m → False
  cL1662 : ∀ m : Model G, W0 m → W7 m → W28 m → W128 m → W160 m → False
  cL1740 : ∀ m : Model G, W0 m → W7 m → W43 m → W67 m → W129 m → False
  cL1752 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → W120 m → False
  cL1731 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W79 m → W129 m → False
  cL1652 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W129 m → W159 m → False
  cL1814 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W80 m → W121 m → False
  cK76 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → False
  cL1847 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W61 m → False
  cL1880 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W46 m → False
  cL1905 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W35 m → W129 m → False
  cL1873 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W31 m → W127 m → False
  cL1895 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W66 m → W138 m → False
  cL1916 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W80 m → W123 m → False
  cL1910 : ∀ m : Model G, W0 m → W7 m → W16 m → W80 m → W123 m → W141 m → False
  cL1924 : ∀ m : Model G, W0 m → W8 m → W61 m → False
  cL1944 : ∀ m : Model G, W0 m → W7 m → W47 m → W123 m → False
  cL1934 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W83 m → False
  cL1943 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W180 m → False
  cL1926 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W139 m → False
  cL1932 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W120 m → False
  cL1964 : ∀ m : Model G, W0 m → W7 m → W29 m → W79 m → W141 m → False
  cL1973 : ∀ m : Model G, W0 m → W7 m → W29 m → W120 m → W128 m → False
  cL1956 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W120 m → False
  cL1939 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W63 m → False
  cL1965 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W121 m → False
  cL1985 : ∀ m : Model G, W0 m → W7 m → W127 m → W142 m → False
  cL2011 : ∀ m : Model G, W0 m → W11 m → W29 m → False
  cL1991 : ∀ m : Model G, W0 m → W7 m → W42 m → W125 m → False
  cL1998 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W64 m → False
  cL2007 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W131 m → False
  cL2003 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W63 m → False
  cL2014 : ∀ m : Model G, W0 m → W7 m → W28 m → W124 m → W158 m → False
  cL2008 : ∀ m : Model G, W0 m → W7 m → W29 m → W45 m → W80 m → False
  cL2006 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W123 m → False
  cL2009 : ∀ m : Model G, W0 m → W8 m → W17 m → W127 m → W139 m → False
  cL2002 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W35 m → W158 m → False
  cL2034 : ∀ m : Model G, W0 m → W7 m → W125 m → False
  cL2035 : ∀ m : Model G, W0 m → W7 m → W42 m → W70 m → False
  cL2018 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W129 m → False
  cL2043 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → False
  cL2025 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W141 m → False
  cL2028 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W61 m → False
  cL2031 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W69 m → False
  cL2032 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W131 m → False
  cL2036 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W141 m → False
  cL2021 : ∀ m : Model G, W0 m → W8 m → W17 m → W65 m → W139 m → False
  cL2022 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W61 m → False
  cK67 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → False
  ct15060 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W65 m → W121 m → W142 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL2053 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → False
  cL2052 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → False
  cL2066 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → False
  cL2061 : ∀ m : Model G, W0 m → W7 m → W45 m → W122 m → False
  cL2063 : ∀ m : Model G, W0 m → W7 m → W120 m → W128 m → False
  cL2068 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → False
  cL2055 : ∀ m : Model G, W0 m → W8 m → W29 m → W82 m → False
  cL2054 : ∀ m : Model G, W0 m → W8 m → W29 m → W129 m → False
  cL2051 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W46 m → False
  cL2069 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W34 m → False
  cL2067 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → False
  cL2070 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W83 m → False
  cL2062 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → False
  cL2065 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W61 m → False

theorem t15061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h121 : W121 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL2006 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last h44) (Seeds.swap_first h63) (Seeds.swap_last h121))
    (fun h64 => ctx.cK67 m h0 h7 h26 h64 h121)
    (fun h65 => ctx.ct15060 m h0 h7 h26 h44 h65 h121 h142)

theorem t15062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h142 : W142 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1658 m h0 h7 h26 h44 h120)
    (fun h121 => t15061 ctx m h0 h7 h26 h44 h121 h142)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem t15063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL2011 (r1116 m) h139 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t15062 ctx m h0 h7 h26 h44 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L2053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) : False :=
  t15063 ctx m h0 h7 h26 h44

theorem t15064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => ctx.cK67 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h15) (Seeds.swap_last h143))
    (fun h16 => ctx.cL241 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h42 (Seeds.swap_first h16) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h17 => ctx.cL2007 (r126 m) h7 h0 h17 h79 (Seeds.swap_last h143))

theorem t15065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1924 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h64 => Seeds.unit66 (r2239 m) (Seeds.swap_first h120) (Seeds.swap_last h42) (Seeds.swap_last h79) (Seeds.swap_last h64))
    (fun h65 => t15064 ctx m h0 h7 h42 h65 h79 h120 h143)

theorem t15066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t15065 ctx m h0 h7 h26 h42 h79 h120 h143)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => L2053 ctx m h0 h7 h26 h44)
    (fun h45 => ctx.cL2035 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h120))
    (fun h46 => ctx.cL1964 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t15067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1991 (r396 m) h79 (Seeds.swap_last h7) h26 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => ctx.cL1619 m h0 h7 h26 h120 h142)
    (fun h143 => t15066 ctx m h0 h7 h26 h79 h120 h143)

theorem t15068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1991 (r396 m) h79 (Seeds.swap_last h7) h26 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL1934 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h141 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h142 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cK67 (r396 m) h79 (Seeds.swap_last h7) h42 (Seeds.swap_first h15) (Seeds.swap_last h143))

theorem t15069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch7 m
    (fun h42 => t15068 ctx m h0 h7 h15 h26 h42 h65 h79 h121)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => L2053 ctx m h0 h7 h26 h44)
    (fun h45 => ctx.cL20 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h15))
    (fun h46 => ctx.cL1965 m h0 h7 h15 h26 h46 h121)
    (fun h47 => ctx.cL2034 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h47)

theorem t15070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => ctx.cL2007 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h79))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL2018 m h0 h7 h16 h26 h129)
    (fun h130 => Seeds.unit80 (r1507 m) (Seeds.swap_last h143) h121 h42 h130 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h131 => ctx.cL2014 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h0) (Seeds.swap_last h131))

theorem t15071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => t15070 ctx m h0 h7 h16 h26 h42 h65 h66 h79 h121 h143)
    (fun h67 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL2035 (r396 m) h79 (Seeds.swap_last h7) h26 h69)
    (fun h70 => ctx.cL2035 m h0 h7 h42 h70)
    (fun h71 => ctx.cL20 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t15072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t15071 ctx m h0 h7 h16 h26 h42 h65 h79 h121 h143)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => L2053 ctx m h0 h7 h26 h44)
    (fun h45 => ctx.cL1122 (r3072 m) (Seeds.swap_last (Seeds.swap_first h45)) h143 (Seeds.swap_last h121) (Seeds.swap_first h65) h16)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL2043 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h47 (Seeds.swap_first h16))

theorem t15073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1991 (r396 m) h79 (Seeds.swap_last h7) h26 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL241 m h0 h7 h16 h26 h65 h79 h141)
    (fun h142 => ctx.cL1160 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h79)) h121 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h143 => t15072 ctx m h0 h7 h16 h26 h65 h79 h121 h143)

theorem t15074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r716 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h26 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1991 (r396 m) h79 (Seeds.swap_last h7) h26 (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h141 => ctx.cL1873 (r126 m) h7 h0 h17 (Seeds.swap_first h65) h79 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL2007 (r126 m) h7 h0 h17 h79 (Seeds.swap_last h143))

theorem t15075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL2028 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h26 (Seeds.swap_last h14))
    (fun h15 => t15069 ctx m h0 h7 h15 h26 h65 h79 h121)
    (fun h16 => t15073 ctx m h0 h7 h16 h26 h65 h79 h121)
    (fun h17 => t15074 ctx m h0 h7 h17 h26 h65 h79 h121)

theorem t15076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL2007 (r170 m) (Seeds.swap_last h7) h79 h63 h0 h121)
    (fun h64 => ctx.cK67 m h0 h7 h26 h64 h121)
    (fun h65 => t15075 ctx m h0 h7 h26 h65 h79 h121)

theorem t15077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) : False :=
  branch20 m
    (fun h120 => t15067 ctx m h0 h7 h26 h79 h120)
    (fun h121 => t15076 ctx m h0 h7 h26 h79 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem L2052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h79 : W79 m) : False :=
  t15077 ctx m h0 h7 h26 h79

theorem t15078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => ctx.cK67 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 h7 h65)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => ctx.cL2034 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h0))
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem L2066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) : False :=
  t15078 ctx m h0 h7 h27 h65

theorem t15079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => L2053 ctx (r852 m) h15 (Seeds.swap_first h0) h127 h122)
    (fun h128 => ctx.cL518 (r126 m) h7 h0 h62 h27 h128)
    (fun h129 => ctx.cL1943 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_first h81) (Seeds.swap_first h27) h129)
    (fun h130 => ctx.cL1944 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h130 (Seeds.swap_last h62))
    (fun h131 => ctx.cL2035 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h45 h131)

theorem t15080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => ctx.cL2011 (r516 m) h80 (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h81 => t15079 ctx m h0 h7 h15 h27 h45 h62 h81 h122)
    (fun h82 => ctx.cL1985 (r852 m) h15 (Seeds.swap_first h0) h82 h62)
    (fun h83 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t15081 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => L2052 ctx (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last h45) h122)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL508 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_last h80) (Seeds.swap_first h27) (Seeds.swap_first h45) (Seeds.swap_first h122) (Seeds.swap_first h141))
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cK76 (r3390 m) h143 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t15082 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h62 : W62 m) (h82 : W82 m) (h122 : W122 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1561 (r168 m) (Seeds.swap_last h7) h62 h82 h16 (Seeds.swap_first h45) h96 h141)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => ctx.cL779 (r168 m) (Seeds.swap_last h7) h62 h82 h27 (Seeds.swap_last h98) (Seeds.swap_first h122))
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => ctx.cL12 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h27) h45 (Seeds.swap_last h100))
    (fun h101 => L2066 ctx (r2556 m) h159 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t15083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h62 : W62 m) (h82 : W82 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL1018 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h141) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h159 => t15082 ctx m h0 h7 h16 h27 h32 h45 h62 h82 h122 h141 h159)
    (fun h160 => ctx.cL900 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h160 h45 h82)
    (fun h161 => ctx.cL2035 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t15084 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h82 : W82 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1662 (r26 m) (Seeds.swap_last h0) h31 h16 (Seeds.swap_last h122) h141)
    (fun h32 => t15083 ctx m h0 h7 h16 h27 h32 h45 h62 h82 h122 h141)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL1924 (r968 m) h27 (Seeds.swap_last h34) h45)
    (fun h35 => Seeds.unit100 (r1785 m) h122 (Seeds.swap_last h35) h141 (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h27)))

theorem t15085 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h82 : W82 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => L2052 ctx (r1226 m) (Seeds.swap_last h16) (Seeds.swap_last h138) (Seeds.swap_last h45) h122)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t15084 ctx m h0 h7 h16 h27 h45 h62 h82 h122 h141)
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL147 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h62) (Seeds.swap_last h27))

theorem t15086 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => t15081 ctx m h7 h16 h27 h45 h62 h80 h122)
    (fun h81 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => t15085 ctx m h0 h7 h16 h27 h45 h62 h82 h122)
    (fun h83 => ctx.cL2011 (r128 m) h7 h16 h83)

theorem t15087 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL2008 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_first h27) (Seeds.swap_first h45) (Seeds.swap_last h14))
    (fun h15 => t15080 ctx m h0 h7 h15 h27 h45 h62 h122)
    (fun h16 => t15086 ctx m h0 h7 h16 h27 h45 h62 h122)
    (fun h17 => ctx.cL2031 (r126 m) h7 h0 h17 h27 h45)

theorem t15088 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1943 m h0 h7 h15 h29 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL1944 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h182) (Seeds.swap_last h0))
    (fun h183 => L2052 ctx (r3134 m) (Seeds.swap_first h81) (Seeds.swap_first h62) (Seeds.swap_first h183) (Seeds.swap_first h29))
    (fun h184 => ctx.cL2035 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h45) (Seeds.swap_last h184))
    (fun h185 => ctx.cL28 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h185) (Seeds.swap_last h7))

theorem t15089 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL2011 (r482 m) h14 h45 h81)
    (fun h15 => t15088 ctx m h0 h7 h15 h29 h45 h62 h81 h122)
    (fun h16 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h17 => ctx.cL1985 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_first h62) h17 h0)

theorem t15090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h45 : W45 m) (h83 : W83 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => ctx.cL508 m h0 h7 h14 h29 h45 h122 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL1924 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h83) (Seeds.swap_first h140))
    (fun h141 => L2052 ctx (r3408 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h122))
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t15091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => L2066 ctx (r2340 m) (Seeds.swap_first h156) (Seeds.swap_last h29) (Seeds.swap_last h34) (Seeds.swap_first h98))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL454 (r126 m) h7 h0 h17 h62 (Seeds.swap_first h29) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.five40 (r372 m) (Seeds.swap_last h7) (Seeds.swap_first h29) h62 (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL1018 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 h138 h83 (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t15092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1561 (r126 m) h7 h0 h17 h83 h45 h31 (Seeds.swap_first h138))
    (fun h32 => ctx.cL452 (r126 m) h7 h0 h17 h62 (Seeds.swap_first h29) h32)
    (fun h33 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => t15091 ctx m h0 h7 h17 h29 h34 h45 h62 h83 h98 h138)
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t15093 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1662 (r416 m) (Seeds.swap_last h62) h96 h83 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h138))
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => t15092 ctx m h0 h7 h17 h29 h45 h62 h83 h98 h138)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL2014 (r1946 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h45) (Seeds.swap_first h100))
    (fun h101 => ctx.cL1924 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) h101)

theorem t15094 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) : False :=
  branch23 m
    (fun h138 => t15093 ctx m h0 h7 h17 h29 h45 h62 h83 h122 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => ctx.cL147 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h45) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h141 => L2052 ctx (r3408 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h122))
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t15095 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h83 : W83 m) (h122 : W122 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t15090 ctx m h0 h7 h14 h29 h45 h83 h122)
    (fun h15 => ctx.cL20 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h16 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)
    (fun h17 => t15094 ctx m h0 h7 h17 h29 h45 h62 h83 h122)

theorem t15096 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => ctx.cL2008 m h0 h7 h29 h45 h80)
    (fun h81 => t15089 ctx m h0 h7 h29 h45 h62 h81 h122)
    (fun h82 => ctx.cL2031 (r168 m) (Seeds.swap_last h7) h62 h82 (Seeds.swap_first h29) (Seeds.swap_first h45))
    (fun h83 => t15095 ctx m h0 h7 h29 h45 h62 h83 h122)

theorem t15097 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h62 : W62 m) (h122 : W122 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL2011 (r1110 m) h122 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h27 => t15087 ctx m h0 h7 h27 h45 h62 h122)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => t15096 ctx m h0 h7 h29 h45 h62 h122)

theorem t15098 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t15097 ctx m h0 h7 h45 h62 h122)
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L2061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h45 : W45 m) (h122 : W122 m) : False :=
  t15098 ctx m h0 h7 h45 h122

theorem t15099 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => ctx.cL1932 m h0 h7 h26 h68 h120)
    (fun h27 => L2053 ctx (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h120 (Seeds.swap_last h128))
    (fun h28 => ctx.cL1924 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h120)
    (fun h29 => ctx.cL1973 m h0 h7 h29 h120 h128)

theorem t15100 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h120 : W120 m) (h128 : W128 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t15099 ctx m h0 h7 h68 h120 h128)
    (fun h69 => ctx.cL2011 (r1692 m) h69 h0 (Seeds.swap_first h128))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem L2063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h120 : W120 m) (h128 : W128 m) : False :=
  t15100 ctx m h0 h7 h120 h128

theorem t15101 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h71 : W71 m) (h78 : W78 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1448 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_first h63) (Seeds.swap_last h14) (Seeds.swap_last h8))
    (fun h97 => ctx.cL2036 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h0) h97 (Seeds.swap_last h14))
    (fun h98 => ctx.cL2036 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h63)) h98 (Seeds.swap_last h0) h78)
    (fun h99 => ctx.cL1924 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) h99)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => L2061 ctx (r506 m) (Seeds.swap_last h14) (Seeds.swap_last h78) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t15102 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h71 : W71 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => t15101 ctx m h0 h8 h14 h29 h63 h71 h78 h143)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1910 (r3132 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h63) (Seeds.swap_first h29) (Seeds.swap_last h14) h0)
    (fun h82 => ctx.cL1985 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) h0 h63)
    (fun h83 => Seeds.unit6 (r3360 m) h83 (Seeds.swap_first h8) (Seeds.swap_first h14))

theorem t15103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) (h71 : W71 m) (h143 : W143 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL2003 (r24 m) (Seeds.swap_last h0) h25 h8 h14 (Seeds.swap_first h63))
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL329 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h63))
    (fun h28 => L2063 ctx (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) h0 h14)
    (fun h29 => t15102 ctx m h0 h8 h14 h29 h63 h71 h143)

theorem t15104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) (h71 : W71 m) : False :=
  branch23 m
    (fun h138 => ctx.cL2011 (r900 m) h138 (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h139 => ctx.cL20 (r3036 m) (Seeds.swap_first h139) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h140 => ctx.cL20 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_first h8))
    (fun h141 => ctx.cL20 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h142 => ctx.cL20 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h143 => t15103 ctx m h0 h8 h14 h63 h71 h143)

theorem t15105 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) : False :=
  branch11 m
    (fun h66 => L2053 ctx (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h8))
    (fun h67 => ctx.cL1924 (r2 m) h0 h14 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL1985 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) h63 (Seeds.swap_last h8))
    (fun h71 => t15104 ctx m h0 h8 h14 h63 h71)

theorem L2068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h63 : W63 m) : False :=
  t15105 ctx m h0 h8 h14 h63

theorem t15106 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h47 : W47 m) (h60 : W60 m) (h67 : W67 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1916 (r2220 m) (Seeds.swap_first h96) h29 h60 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h123)) h47)
    (fun h97 => L2052 ctx (r278 m) h67 h60 h97 (Seeds.swap_last h8))
    (fun h98 => Seeds.unit6 (r1928 m) h82 (Seeds.swap_first h60) (Seeds.swap_first h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1496 m) (Seeds.swap_last (Seeds.swap_first h60)) h82 h100)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t15107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h47 : W47 m) (h60 : W60 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r182 m) (Seeds.swap_last h60) (Seeds.swap_last h66))
    (fun h67 => t15106 ctx m h0 h8 h29 h47 h60 h67 h82 h123)
    (fun h68 => L2068 ctx (r150 m) h60 h0 h68 h29)
    (fun h69 => ctx.cL2018 (r1472 m) (Seeds.swap_first h60) h69 h0 h82 h29)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t15108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => L2052 ctx (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h0 h42)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL1814 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h82 h0 (Seeds.swap_first h29) (Seeds.swap_last h44) (Seeds.swap_last h123))
    (fun h45 => ctx.cL1371 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => ctx.cL2011 (r362 m) h8 h46 h82)
    (fun h47 => t15107 ctx m h0 h8 h29 h47 h60 h82 h123)

theorem t15109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) (h82 : W82 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h121 => ctx.cL2034 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => t15108 ctx m h0 h8 h29 h60 h82 h123)
    (fun h124 => ctx.cL1924 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t15110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h82 : W82 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h97 => ctx.cL2011 (r422 m) h97 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h98 => ctx.cL20 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL1956 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_first h8))
    (fun h101 => Seeds.five2 (r3318 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t15111 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h82 : W82 m) (h120 : W120 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1394 (r872 m) h120 h127 (Seeds.swap_first h0) h143 (Seeds.swap_last h29) (Seeds.swap_last h82))
    (fun h128 => L2068 ctx (r870 m) h120 (Seeds.swap_first h0) h128 (Seeds.swap_last h29))
    (fun h129 => L2066 ctx (r1718 m) h129 (Seeds.swap_first h120) h184 (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h130 => ctx.cL2014 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t15112 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h82 : W82 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL2034 (r896 m) (Seeds.swap_last h120) h139 h184)
    (fun h140 => ctx.cL20 (r896 m) (Seeds.swap_last h120) h140 h184)
    (fun h141 => ctx.cL2028 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h82) (Seeds.swap_first h141) (Seeds.swap_first h29))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => t15111 ctx m h0 h8 h29 h64 h82 h120 h143 h184)

theorem t15113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h82 : W82 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t15112 ctx m h0 h8 h29 h64 h82 h120 h184)
    (fun h121 => ctx.cL1705 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h184) (Seeds.swap_last h82))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cK67 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last h123) h0)
    (fun h124 => ctx.cL1924 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t15114 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h13 : W13 m) (h29 : W29 m) (h64 : W64 m) (h82 : W82 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit0 (r122 m) h13 h66)
    (fun h67 => ctx.cL1264 (r132 m) h13 h0 h67 h64 h29 (Seeds.swap_first h185))
    (fun h68 => Seeds.unit60 (r1326 m) h8 (Seeds.swap_last h68) (Seeds.swap_last h185))
    (fun h69 => ctx.cL1924 (r1694 m) h69 (Seeds.swap_last h64) h82)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL1880 (r132 m) h13 h0 (Seeds.swap_last h8) (Seeds.swap_first h71) h82 h64)

theorem t15115 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cL2032 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h16)
    (fun h121 => ctx.cL2014 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h8) (Seeds.swap_last h16))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cK67 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last h123) h0)
    (fun h124 => ctx.cL1924 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t15116 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h82 : W82 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => t15114 ctx m h0 h8 h13 h29 h64 h82 h185)
    (fun h14 => Seeds.unit60 (r2841 m) (Seeds.swap_last h185) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h15 => ctx.cL2025 (r722 m) (Seeds.swap_first h0) h15 h8 (Seeds.swap_last h29) h82)
    (fun h16 => t15115 ctx m h0 h8 h16 h29 h64)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t15117 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h82 : W82 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1847 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h82) h180 (Seeds.swap_first h29))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => L2052 ctx (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_first h183))
    (fun h184 => t15113 ctx m h0 h8 h29 h64 h82 h184)
    (fun h185 => t15116 ctx m h0 h8 h29 h64 h82 h185)

theorem t15118 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h82 : W82 m) : False :=
  branch10 m
    (fun h60 => t15109 ctx m h0 h8 h29 h60 h82)
    (fun h61 => ctx.cL1924 m h0 h8 h61)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t15110 ctx m h0 h8 h29 h63 h82)
    (fun h64 => t15117 ctx m h0 h8 h29 h64 h82)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L2055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h82 : W82 m) : False :=
  t15118 ctx m h0 h8 h29 h82

theorem t15119 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => ctx.cL2002 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h139 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL2025 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_first h8) (Seeds.swap_first h44) (Seeds.swap_last h63))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL1998 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_first h8) (Seeds.swap_last h46) h129)
    (fun h47 => ctx.cL1652 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h29) (Seeds.swap_last h47))

theorem t15120 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t15119 ctx m h0 h8 h29 h63 h120 h129 h139)
    (fun h140 => ctx.cL1905 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h140 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h29))
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => ctx.cL2018 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h142 (Seeds.swap_last h29))
    (fun h143 => L2055 ctx (r1728 m) (Seeds.swap_last h63) (Seeds.swap_first h120) h0 (Seeds.swap_last h143))

theorem t15121 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r152 m) h66 h78)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => L2055 ctx (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h120) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => L2055 ctx m h0 h8 h29 h82)
    (fun h83 => L2055 ctx (r1758 m) (Seeds.swap_last h129) (Seeds.swap_first h66) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t15122 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => t15121 ctx m h0 h8 h29 h64 h66 h120 h129)
    (fun h67 => ctx.cL1926 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h67)
    (fun h68 => ctx.cL2011 (r1716 m) h129 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL1731 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h70) (Seeds.swap_last h29))
    (fun h71 => ctx.cL1534 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h64) (Seeds.swap_last h71) (Seeds.swap_last h29))

theorem t15123 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h61 => ctx.cL1924 m h0 h8 h61)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t15120 ctx m h0 h8 h29 h63 h120 h129)
    (fun h64 => t15122 ctx m h0 h8 h29 h64 h120 h129)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t15124 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h129 : W129 m) : False :=
  branch20 m
    (fun h120 => t15123 ctx m h0 h8 h29 h120 h129)
    (fun h121 => ctx.cL2007 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_first h8))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => ctx.cL1924 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h29) (Seeds.swap_first h124))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L2054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h29 : W29 m) (h129 : W129 m) : False :=
  t15124 ctx m h0 h8 h29 h129

theorem t15125 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1752 m h0 h7 h14 h26 h46 h120)
    (fun h121 => ctx.cL2021 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h26))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem t15126 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h83 : W83 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1926 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h83) (Seeds.swap_last h138) h26)
    (fun h139 => L2066 ctx (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h14) h7)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t15125 ctx m h0 h7 h14 h26 h46 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t15127 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L2052 ctx m h0 h7 h26 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL2034 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h46)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t15126 ctx m h0 h7 h14 h26 h46 h83)

theorem L2051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) : False :=
  t15127 ctx m h0 h7 h14 h26 h46

theorem t15128 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1102 (r62 m) h42 h26 h7 h34 h15 (Seeds.swap_last h0))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => L2053 ctx m h0 h7 h26 h44)
    (fun h45 => L2053 ctx (r722 m) (Seeds.swap_first h0) h15 h34 h45)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL2034 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h47)

theorem L2069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) : False :=
  t15128 ctx m h0 h7 h15 h26 h34

theorem t15129 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => L2052 ctx (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_last h15) (Seeds.swap_last h120))
    (fun h121 => ctx.cL1965 m h0 h7 h15 h26 h46 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem t15130 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t15129 ctx m h0 h7 h15 h26 h46 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL2034 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) h7)

theorem L2067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) : False :=
  t15130 ctx m h0 h7 h15 h26 h46

theorem t15131 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h83 : W83 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1939 (r126 m) h7 h0 (Seeds.swap_first h15) h61 h83 h28)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1740 (r722 m) (Seeds.swap_first h0) h15 h46 h121 h63)
    (fun h64 => ctx.cL20 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h64)
    (fun h65 => ctx.cL2009 (r1088 m) h28 (Seeds.swap_last h46) h7 (Seeds.swap_first h65) h83)

theorem t15132 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h83 : W83 m) (h121 : W121 m) : False :=
  branch7 m
    (fun h42 => L2052 ctx (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h42))
    (fun h43 => ctx.cL2034 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 h15)
    (fun h44 => ctx.cL689 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) h44 (Seeds.swap_last h83))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => t15131 ctx m h0 h7 h15 h28 h46 h83 h121)
    (fun h47 => ctx.cL2034 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h47)

theorem t15133 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h83 : W83 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL1895 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h140 => L2066 ctx (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h140 (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL565 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) h142 h124 (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t15134 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h83 : W83 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1924 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h120)
    (fun h121 => t15132 ctx m h0 h7 h15 h28 h83 h121)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL2011 (r1086 m) h28 h7 (Seeds.swap_first h123))
    (fun h124 => t15133 ctx m h0 h7 h15 h28 h83 h124)
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem L2070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h83 : W83 m) : False :=
  t15134 ctx m h0 h7 h15 h28 h83

theorem t15135 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL2022 m h0 h7 h16 h27 h43 h61)
    (fun h62 => L2061 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h43 (Seeds.swap_last h62))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => ctx.cL2034 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h27)
    (fun h65 => ctx.cL2043 m h0 h7 h16 h27 h65)

theorem L2062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) : False :=
  t15135 ctx m h0 h7 h16 h27 h43

theorem t15136 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1924 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h120)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL2011 (r1086 m) h28 h7 (Seeds.swap_first h123))
    (fun h124 => L2055 ctx (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h61) (Seeds.swap_last h16))
    (fun h125 => ctx.cL2034 m h0 h7 h125)

theorem L2065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h61 : W61 m) : False :=
  t15136 ctx m h0 h7 h16 h28 h61

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L2053 ctx, L2052 ctx, L2066 ctx, L2061 ctx, L2063 ctx, L2068 ctx, L2055 ctx, L2054 ctx, L2051 ctx, L2069 ctx, L2067 ctx, L2070 ctx, L2062 ctx, L2065 ctx⟩

end SevenDirections.Checked.B196
