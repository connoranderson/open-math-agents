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
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 194. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B193

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL592 : ∀ m : Model G, W0 m → W7 m → W43 m → W71 m → W99 m → False
  cL354 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W98 m → W120 m → False
  cL368 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W64 m → W96 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL745 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W129 m → W185 m → False
  cL751 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W130 m → W140 m → False
  cL960 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W45 m → W64 m → W69 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1095 : ∀ m : Model G, W0 m → W8 m → W32 m → W82 m → W99 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1383 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W138 m → False
  cL1530 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → False
  cL1501 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W123 m → W138 m → False
  cL1455 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W66 m → W124 m → False
  cL1355 : ∀ m : Model G, W0 m → W7 m → W29 m → W66 m → W79 m → W141 m → False
  cL1517 : ∀ m : Model G, W0 m → W7 m → W33 m → W68 m → W139 m → W180 m → False
  cL1504 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W66 m → W131 m → False
  cL1724 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W159 m → False
  cL1751 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W65 m → False
  cL1657 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W125 m → W139 m → False
  cL1731 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W79 m → W129 m → False
  cL1739 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W70 m → W126 m → False
  cL1754 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W124 m → W143 m → False
  cL1877 : ∀ m : Model G, W0 m → W7 m → W14 m → W120 m → W160 m → False
  cL1908 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W157 m → False
  cL1847 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W61 m → False
  cL1901 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → False
  cL1840 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W125 m → False
  cL1906 : ∀ m : Model G, W0 m → W7 m → W32 m → W66 m → W160 m → False
  cL1886 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W140 m → False
  cL1836 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W97 m → False
  cL1868 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W126 m → False
  cL1924 : ∀ m : Model G, W0 m → W8 m → W61 m → False
  cL1931 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → False
  cL1944 : ∀ m : Model G, W0 m → W7 m → W47 m → W123 m → False
  cL1938 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → False
  cL1923 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W130 m → False
  cL1934 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W83 m → False
  cL1935 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → False
  cL1983 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W131 m → False
  cL1963 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W66 m → False
  cL1980 : ∀ m : Model G, W0 m → W7 m → W42 m → W125 m → W141 m → False
  cL1954 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W143 m → False
  cL1961 : ∀ m : Model G, W0 m → W8 m → W35 m → W46 m → W63 m → False
  cL1922 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W63 m → False
  cL1952 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W81 m → False
  cL1933 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W159 m → False
  cL1965 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W121 m → False
  cL1967 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W121 m → False
  cK50 : ∀ m : Model G, W0 m → W7 m → W25 m → W62 m → W122 m → False
  cL2011 : ∀ m : Model G, W0 m → W11 m → W29 m → False
  ct14722 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → False
  cL1996 : ∀ m : Model G, W0 m → W7 m → W14 m → W125 m → False
  cL2016 : ∀ m : Model G, W0 m → W7 m → W27 m → W185 m → False
  cL1986 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → False
  ct14741 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → False
  cL1991 : ∀ m : Model G, W0 m → W7 m → W42 m → W125 m → False
  cL1990 : ∀ m : Model G, W0 m → W7 m → W44 m → W125 m → False
  cL1989 : ∀ m : Model G, W0 m → W7 m → W46 m → W125 m → False
  cL1992 : ∀ m : Model G, W0 m → W7 m → W125 m → W127 m → False
  cL1993 : ∀ m : Model G, W0 m → W7 m → W125 m → W128 m → False
  cL1994 : ∀ m : Model G, W0 m → W7 m → W125 m → W131 m → False
  cL2010 : ∀ m : Model G, W0 m → W7 m → W125 m → W160 m → False
  cL2012 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W71 m → False
  cL2001 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W157 m → False
  cL1998 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W64 m → False
  cL1995 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W125 m → False
  cL2007 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W131 m → False
  cL1999 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W125 m → False
  cL2004 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W130 m → False
  cL1997 : ∀ m : Model G, W0 m → W7 m → W16 m → W79 m → W125 m → False
  cL2003 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W63 m → False
  cL2014 : ∀ m : Model G, W0 m → W7 m → W28 m → W124 m → W158 m → False
  ct14833 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W31 m → W45 m → W80 m → False
  ct14834 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W32 m → W45 m → W80 m → W138 m → False
  ct14835 : ∀ m : Model G, W0 m → W7 m → W29 m → W45 m → W80 m → W120 m → W141 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL2008 : ∀ m : Model G, W0 m → W7 m → W29 m → W45 m → W80 m → False
  cL1987 : ∀ m : Model G, W0 m → W7 m → W120 m → W130 m → W140 m → False
  cL2006 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W123 m → False
  cL2005 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W123 m → False
  cL2009 : ∀ m : Model G, W0 m → W8 m → W17 m → W127 m → W139 m → False
  cL2002 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W35 m → W158 m → False
  cK73 : ∀ m : Model G, W0 m → W7 m → W27 m → W64 m → W125 m → False
  cL2034 : ∀ m : Model G, W0 m → W7 m → W125 m → False
  cL2035 : ∀ m : Model G, W0 m → W7 m → W42 m → W70 m → False
  cL2039 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W184 m → False
  ct14911 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W83 m → W120 m → W139 m → False

theorem t14836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => ctx.ct14835 m h0 h7 h29 h45 h80 h120 h141)
    (fun h121 => ctx.cL2010 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h7) (Seeds.swap_last h80))
    (fun h122 => ctx.cL1731 (r3158 m) (Seeds.swap_first h141) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h16))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t14837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h45 : W45 m) (h80 : W80 m) : False :=
  branch23 m
    (fun h138 => ctx.ct14834 m h0 h7 h16 h29 h32 h45 h80 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => t14836 ctx m h0 h7 h16 h29 h45 h80 h141)
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL1924 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t14838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct14833 m h0 h7 h16 h29 h31 h45 h80)
    (fun h32 => t14837 ctx m h0 h7 h16 h29 h32 h45 h80)
    (fun h33 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL20 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t14839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) (h122 : W122 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1908 (r126 m) h7 h0 h17 h80 h180)
    (fun h181 => ctx.cL140 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h17))
    (fun h182 => ctx.cL1944 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h183 => ctx.cL1906 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) h143 (Seeds.swap_first h183) (Seeds.swap_last h17))
    (fun h184 => ctx.cL1530 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h184) h0)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t14840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1961 (r870 m) h120 (Seeds.swap_first h0) h143 (Seeds.swap_last h17) (Seeds.swap_last h29))
    (fun h121 => ctx.cL2010 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h7) (Seeds.swap_last h80))
    (fun h122 => t14839 ctx m h0 h7 h17 h29 h45 h80 h122 h143)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1754 m h0 h7 h29 h80 h124 h143)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t14841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) : False :=
  branch23 m
    (fun h138 => ctx.cL745 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h45) h0 (Seeds.swap_first h29))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => ctx.cL1924 (r1448 m) (Seeds.swap_first h7) h17 h141)
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => t14840 ctx m h0 h7 h17 h29 h45 h80 h143)

theorem t14842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL2011 (r516 m) h80 (Seeds.swap_first h15) (Seeds.swap_first h45))
    (fun h16 => t14838 ctx m h0 h7 h16 h29 h45 h80)
    (fun h17 => t14841 ctx m h0 h7 h17 h29 h45 h80)

theorem L2008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h80 : W80 m) : False :=
  t14842 ctx m h0 h7 h29 h45 h80

theorem t14843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h45 : W45 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => ctx.cL1923 (r26 m) (Seeds.swap_last h0) h31 h26 h15 h125)
    (fun h27 => ctx.cL806 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h125)) h45 h27)
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t14844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h45 : W45 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1996 m h0 h7 h14 h125)
    (fun h15 => t14843 ctx m h0 h7 h15 h31 h45 h125)
    (fun h16 => ctx.cL1995 m h0 h7 h16 h31 h125)
    (fun h17 => ctx.cL1997 (r126 m) h7 h0 h17 h31 (Seeds.swap_last (Seeds.swap_first h125)))

theorem L1988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h45 : W45 m) (h125 : W125 m) : False :=
  t14844 ctx m h0 h7 h31 h45 h125

theorem t14845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h83 : W83 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1996 m h0 h7 h14 h125)
    (fun h15 => ctx.cL2012 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h16 => ctx.cL2011 (r128 m) h7 h16 h83)
    (fun h17 => ctx.cL1997 (r126 m) h7 h0 h17 h31 (Seeds.swap_last (Seeds.swap_first h125)))

theorem L2013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h83 : W83 m) (h125 : W125 m) : False :=
  t14845 ctx m h0 h7 h31 h83 h125

theorem t14846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1657 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h79 h47 h32)
    (fun h80 => ctx.cL1840 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 (Seeds.swap_last (Seeds.swap_first h125)) h47)
    (fun h81 => ctx.cL20 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => ctx.cL1986 (r126 m) h7 h0 h82 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t14847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t14846 ctx m h0 h7 h15 h32 h47 h125)
    (fun h16 => ctx.cL1999 m h0 h7 h16 h32 h125)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L2015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h47 : W47 m) (h125 : W125 m) : False :=
  t14847 ctx m h0 h7 h32 h47 h125

theorem t14848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h125 : W125 m) (h157 : W157 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h27 => ctx.cL2012 (r1010 m) (Seeds.swap_last h27) h157 h125 h32 h7)
    (fun h28 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L2000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h32 : W32 m) (h125 : W125 m) (h157 : W157 m) : False :=
  t14848 ctx m h0 h7 h32 h125 h157

theorem t14849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1877 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h120) (Seeds.swap_first h61))
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1924 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h64 => ctx.cL1923 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h140)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t14850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h26 => ctx.cL1877 (r3758 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_first h14) (Seeds.swap_last h120) (Seeds.swap_first h26))
    (fun h27 => ctx.cL1923 m h0 h7 h14 h27 h130)
    (fun h28 => ctx.cL1924 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h120)
    (fun h29 => t14849 ctx m h0 h7 h14 h29 h120 h130 h140)

theorem t14851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t14850 ctx m h0 h7 h14 h120 h130 h140)
    (fun h15 => Seeds.six64 (r722 m) h15 h7 h140 h130 h120 (Seeds.swap_first h0))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem L1987 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h120 : W120 m) (h130 : W130 m) (h140 : W140 m) : False :=
  t14851 ctx m h0 h7 h120 h130 h140

theorem t14852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h60 : W60 m) (h82 : W82 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => ctx.cL2007 (r362 m) h8 h42 (Seeds.swap_first h29) (Seeds.swap_last h60) (Seeds.swap_last h123))
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL1501 (r3012 m) (Seeds.swap_first h45) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h123) h14 (Seeds.swap_first h0))
    (fun h46 => ctx.cK50 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h82) (Seeds.swap_first h143) h8)
    (fun h47 => Seeds.unit6 (r3366 m) h47 (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))

theorem t14853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h60 : W60 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r158 m) h60 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1724 (r3192 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h143) (Seeds.swap_last h123) (Seeds.swap_first h29) h0)
    (fun h82 => t14852 ctx m h0 h8 h14 h29 h60 h82 h123 h143)
    (fun h83 => Seeds.unit6 (r3360 m) h83 (Seeds.swap_first h8) (Seeds.swap_first h14))

theorem t14854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h123 : W123 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => t14853 ctx m h0 h8 h14 h29 h60 h123 h143)
    (fun h61 => ctx.cL1924 m h0 h8 h61)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => ctx.cL1901 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h123) (Seeds.swap_last h143) h0)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t14855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h123 : W123 m) : False :=
  branch23 m
    (fun h138 => ctx.cL2011 (r900 m) h138 (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h139 => ctx.cL20 (r3036 m) (Seeds.swap_first h139) (Seeds.swap_first h8) (Seeds.swap_first h14))
    (fun h140 => ctx.cL20 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_first h14) (Seeds.swap_first h8))
    (fun h141 => ctx.cL20 (r3156 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h142 => ctx.cL20 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h143 => t14854 ctx m h0 h8 h14 h29 h123 h143)

theorem L2006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h14 : W14 m) (h29 : W29 m) (h123 : W123 m) : False :=
  t14855 ctx m h0 h8 h14 h29 h123

theorem t14856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h78 : W78 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1367 m) h123 (Seeds.swap_last (Seeds.swap_first h78)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => ctx.cL1455 (r3126 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h78) (Seeds.swap_last h123) (Seeds.swap_first h97) h0)
    (fun h98 => ctx.cL1965 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) h78 (Seeds.swap_first h29) (Seeds.swap_last h98) h0)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL1992 (r1808 m) h64 (Seeds.swap_first h78) (Seeds.swap_last h100) (Seeds.swap_first h29))
    (fun h101 => Seeds.unit60 (r1351 m) (Seeds.swap_last h17) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t14857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL1938 (r1848 m) (Seeds.swap_last h64) (Seeds.swap_last h123) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h83))
    (fun h183 => ctx.cL1933 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_first h183) (Seeds.swap_last h123) (Seeds.swap_first h64) (Seeds.swap_first h0))
    (fun h184 => ctx.cL1998 (r1734 m) (Seeds.swap_last h123) (Seeds.swap_last h64) h184 (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h185 => ctx.cL354 (r1848 m) (Seeds.swap_last h64) (Seeds.swap_last h123) h185 (Seeds.swap_last (Seeds.swap_first h8)) h17 (Seeds.swap_first h29))

theorem t14858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => t14857 ctx m h0 h8 h17 h29 h64 h83 h123 h126 h141)
    (fun h127 => Seeds.five35 (r1208 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h127) h8 (Seeds.swap_first h123) (Seeds.swap_first h64))
    (fun h128 => ctx.cL1954 (r3750 m) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h0) h123 h8)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit66 (r249 m) h83 h131 (Seeds.swap_first h123) (Seeds.swap_first h64))

theorem t14859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h42 : W42 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch23 m
    (fun h138 => ctx.cL329 (r362 m) h8 h42 h83 h138)
    (fun h139 => ctx.cL1924 (r2906 m) (Seeds.swap_last (Seeds.swap_first h8)) h83 (Seeds.swap_first h139))
    (fun h140 => ctx.cL2010 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h141 => t14858 ctx m h0 h8 h17 h29 h42 h64 h83 h123 h141)
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => ctx.cL20 (r3866 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h8))

theorem t14860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => t14859 ctx m h0 h8 h17 h29 h42 h64 h83 h123)
    (fun h43 => Seeds.unit0 (r396 m) (Seeds.swap_last h8) (Seeds.swap_last h43))
    (fun h44 => ctx.cL1504 (r362 m) h8 (Seeds.swap_last h44) (Seeds.swap_first h29) h17 h0 (Seeds.swap_last h123))
    (fun h45 => ctx.cL1996 (r2882 m) (Seeds.swap_first h8) (Seeds.swap_first h45) (Seeds.swap_first h29) h17)
    (fun h46 => ctx.cL1924 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h83))
    (fun h47 => ctx.cL14 m h0 h8 h17 h47)

theorem t14861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => t14856 ctx m h0 h8 h17 h29 h64 h78 h123)
    (fun h79 => Seeds.unit0 (r372 m) h8 (Seeds.swap_last h79))
    (fun h80 => ctx.cL121 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_last h80) (Seeds.swap_first h29) (Seeds.swap_last h123) h17)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t14860 ctx m h0 h8 h17 h29 h64 h83 h123)

theorem t14862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => ctx.cL1967 (r174 m) (Seeds.swap_last h60) (Seeds.swap_last h8) h0 h17 (Seeds.swap_first h29) (Seeds.swap_last h123))
    (fun h61 => ctx.cL1924 m h0 h8 h61)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t14861 ctx m h0 h8 h17 h29 h64 h123)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L2005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h29 : W29 m) (h123 : W123 m) : False :=
  t14862 ctx m h0 h8 h17 h29 h123

theorem t14863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL2011 (r2582 m) h183 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => Seeds.unit6 (r2552 m) h159 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h160 => ctx.cL1731 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h120) (Seeds.swap_last h0) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h161 => ctx.cL1517 (r2580 m) h183 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h161) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h8)) h17)

theorem t14864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h120 : W120 m) (h127 : W127 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit6 (r6 m) h0 (Seeds.swap_last h60) (Seeds.swap_last h120))
    (fun h61 => ctx.cL1924 m h0 h8 h61)
    (fun h62 => Seeds.unit0 (r366 m) h8 (Seeds.swap_last h62))
    (fun h63 => t14863 ctx m h0 h8 h17 h63 h120 h127 h139 h183)
    (fun h64 => ctx.cL2007 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h8)) h0)
    (fun h65 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t14865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h127 : W127 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => t14864 ctx m h0 h8 h17 h120 h127 h139 h183)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL1954 (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) h139 (Seeds.swap_last h17) (Seeds.swap_first h8))
    (fun h124 => ctx.cL1886 (r3038 m) (Seeds.swap_first h139) (Seeds.swap_first h124) h127 (Seeds.swap_last h17) (Seeds.swap_first h0))
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem t14866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => ctx.cL11 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h139))
    (fun h181 => ctx.cL20 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_first h127))
    (fun h182 => ctx.cL2011 (r1982 m) h182 (Seeds.swap_first h127) (Seeds.swap_first h139))
    (fun h183 => t14865 ctx m h0 h8 h17 h127 h139 h183)
    (fun h184 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h185 => ctx.cL20 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h127)))

theorem L2009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h17 : W17 m) (h127 : W127 m) (h139 : W139 m) : False :=
  t14866 ctx m h0 h8 h17 h127 h139

theorem t14867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h126 : W126 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL1924 (r878 m) h126 h122 h158)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL948 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h126 h7)
    (fun h125 => ctx.cL1999 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 h158 (Seeds.swap_last h35) h7)

theorem t14868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1836 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last h45) (Seeds.swap_last h138) (Seeds.swap_first h129) h16 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL2011 (r1262 m) h158 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => ctx.cL2011 (r1092 m) h45 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL368 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) h143 (Seeds.swap_last h27) h7 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t14869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1924 (r782 m) (Seeds.swap_first h42) h27 (Seeds.swap_last h158))
    (fun h43 => ctx.cL960 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h158 (Seeds.swap_first h129) h7 h43)
    (fun h44 => ctx.cL1868 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h0))
    (fun h45 => t14868 ctx m h0 h7 h16 h27 h35 h45 h129 h158)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t14870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h35 : W35 m) (h130 : W130 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL1931 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h130)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => ctx.cL20 (r3782 m) (Seeds.swap_first h158) (Seeds.swap_first h130) (Seeds.swap_first h124))
    (fun h125 => ctx.cL1999 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) h125 h158 (Seeds.swap_last h35) h7)

theorem t14871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => t14867 ctx m h0 h7 h27 h35 h126 h158)
    (fun h127 => ctx.cL1924 (r722 m) (Seeds.swap_first h0) h16 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t14869 ctx m h0 h7 h16 h27 h35 h129 h158)
    (fun h130 => t14870 ctx m h0 h7 h27 h35 h130 h158)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L2002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h158 : W158 m) : False :=
  t14871 ctx m h0 h7 h16 h27 h35 h158

theorem t14872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1991 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h48) h64)
    (fun h49 => ctx.cL1992 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h47 h49)
    (fun h50 => ctx.cL1993 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h47 h50)
    (fun h51 => ctx.cL1992 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h47) h51)
    (fun h52 => ctx.cL1993 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h47) h52)
    (fun h53 => ctx.cL1994 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h47) (Seeds.swap_last h53))

theorem t14873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h31 : W31 m) (h64 : W64 m) : False :=
  branch7 m
    (fun h42 => L1987 ctx (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h42 h27 h31)
    (fun h43 => L1988 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h15 h43 h64)
    (fun h44 => ctx.cL1989 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h44 h64)
    (fun h45 => ctx.cL18 (r854 m) h15 h45 h64)
    (fun h46 => ctx.cL1990 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h46 h64)
    (fun h47 => t14872 ctx m h0 h7 h15 h27 h31 h47 h64)

theorem t14874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h64 : W64 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t14873 ctx m h0 h7 h15 h27 h31 h64)
    (fun h32 => ctx.cL1995 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h15 h64)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL1996 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h64)
    (fun h35 => ctx.cL1997 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h15 (Seeds.swap_last (Seeds.swap_first h64)))

theorem t14875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h37 : W37 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h161 : W161 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1991 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h48) h64)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL2003 (r433 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) (Seeds.swap_last h50) (Seeds.swap_first h16))
    (fun h51 => ctx.cL2004 (r3023 m) (Seeds.swap_first h51) (Seeds.swap_first h43) (Seeds.swap_last h27) h161 h37)
    (fun h52 => ctx.cL1990 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h52 h64)
    (fun h53 => ctx.cL1996 (r2181 m) (Seeds.swap_first h37) (Seeds.swap_first h27) h35 (Seeds.swap_first h53))

theorem t14876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h161 : W161 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => t14875 ctx m h0 h7 h16 h27 h35 h37 h43 h64 h80 h161)
    (fun h38 => L2005 ctx (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h38) (Seeds.swap_last h161) h43)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL1996 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h64)
    (fun h41 => L2006 ctx (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h41) (Seeds.swap_last h161) h43)

theorem t14877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h53 : W53 m) (h80 : W80 m) : False :=
  branch3 m
    (fun h18 => L2008 ctx (r21 m) h18 h7 (Seeds.swap_first h53) h45 h80)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1083 (r1 m) h0 h7 h20 h27 h53)
    (fun h21 => ctx.cL1986 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h80 h53)
    (fun h22 => L2009 ctx (r3016 m) (Seeds.swap_first h45) (Seeds.swap_last h53) (Seeds.swap_last h7) h16 h22)
    (fun h23 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t14878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h161 : W161 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1991 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h48) h64)
    (fun h49 => ctx.cL2007 (r3017 m) (Seeds.swap_first h45) (Seeds.swap_first h49) (Seeds.swap_last h27) h161 (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h50 => ctx.cL1989 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h50 h64)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL1990 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h52 h64)
    (fun h53 => t14877 ctx m h0 h7 h16 h27 h45 h53 h80)

theorem t14879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h80 : W80 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1924 (r61 m) h42 h7 (Seeds.swap_last h80))
    (fun h43 => t14876 ctx m h0 h7 h16 h27 h35 h43 h64 h80 h161)
    (fun h44 => ctx.cL1924 (r3615 m) (Seeds.swap_first h44) (Seeds.swap_first h35) (Seeds.swap_first h161))
    (fun h45 => t14878 ctx m h0 h7 h16 h27 h35 h45 h64 h80 h161)
    (fun h46 => ctx.cL0 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) h46)
    (fun h47 => ctx.cL20 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t14880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL2001 m h0 h7 h16 h27 h157)
    (fun h158 => L2002 ctx m h0 h7 h16 h27 h35 h158)
    (fun h159 => ctx.cL1 (r2553 m) h125 h159)
    (fun h160 => ctx.cL1 (r2667 m) (Seeds.swap_last h35) h160)
    (fun h161 => t14879 ctx m h0 h7 h16 h27 h35 h64 h80 h161)

theorem t14881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h64 : W64 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => L2000 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h16 h64 h79)
    (fun h80 => t14880 ctx m h0 h7 h16 h27 h35 h64 h80 h125)
    (fun h81 => ctx.cL1 (r1809 m) h64 h81)
    (fun h82 => ctx.cL2010 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h64 h82)
    (fun h83 => ctx.cL2011 (r129 m) h7 h16 h83)

theorem t14882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h64 : W64 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1998 m h0 h7 h16 h31 h64)
    (fun h32 => ctx.cL1999 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h16 h64)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL1 (r1201 m) h16 h34)
    (fun h35 => t14881 ctx m h0 h7 h16 h27 h35 h64 h125)

theorem t14883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h43 : W43 m) (h53 : W53 m) (h64 : W64 m) (h83 : W83 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL2014 (r2953 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h17) h20)
    (fun h21 => ctx.cL1996 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h17 h53)
    (fun h22 => L2015 ctx (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h22 (Seeds.swap_last h53) h64)
    (fun h23 => ctx.cL20 (r1451 m) (Seeds.swap_first h7) h23 h53)

theorem t14884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h43 : W43 m) (h64 : W64 m) (h83 : W83 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1991 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h48) h64)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => ctx.cL1989 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h50 h64)
    (fun h51 => ctx.cL2007 (r2896 m) (Seeds.swap_first h43) (Seeds.swap_first h51) (Seeds.swap_last h7) h83 (Seeds.swap_first h17))
    (fun h52 => ctx.cL1990 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h52 h64)
    (fun h53 => t14883 ctx m h0 h7 h17 h27 h43 h53 h64 h83)

theorem t14885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h21 : W21 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h158 : W158 m) : False :=
  branch8 m
    (fun h48 => ctx.cL1991 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 (Seeds.swap_first h48) h64)
    (fun h49 => ctx.cL2004 (r2902 m) (Seeds.swap_first h49) (Seeds.swap_first h45) (Seeds.swap_last h7) h83 h21)
    (fun h50 => ctx.cL1989 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h50 h64)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL2003 (r1155 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_last h27) (Seeds.swap_last h52) (Seeds.swap_first h32))
    (fun h53 => ctx.cL1996 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h17 h53)

theorem t14886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h83 : W83 m) (h158 : W158 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1986 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h20 h64)
    (fun h21 => t14885 ctx m h0 h7 h17 h21 h27 h32 h45 h64 h83 h158)
    (fun h22 => L2005 ctx (r1449 m) (Seeds.swap_first h7) h17 (Seeds.swap_last h22) (Seeds.swap_last h83) h45)
    (fun h23 => L2006 ctx (r1449 m) (Seeds.swap_first h7) h17 h23 (Seeds.swap_last h83) h45)

theorem t14887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h83 : W83 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1924 (r783 m) (Seeds.swap_first h42) h27 (Seeds.swap_last h158))
    (fun h43 => t14884 ctx m h0 h7 h17 h27 h43 h64 h83)
    (fun h44 => ctx.cL1 (r489 m) h32 h44)
    (fun h45 => t14886 ctx m h0 h7 h17 h27 h32 h45 h64 h83 h158)
    (fun h46 => ctx.cL1 (r1275 m) (Seeds.swap_last h46) (Seeds.swap_last h158))
    (fun h47 => ctx.cL20 (r1449 m) (Seeds.swap_first h7) h17 h47)

theorem t14888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h83 : W83 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => L2013 ctx (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h157 (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h158 => t14887 ctx m h0 h7 h17 h27 h32 h64 h83 h158)
    (fun h159 => ctx.cL1 (r2553 m) h125 h159)
    (fun h160 => ctx.cL2016 (r126 m) h7 h0 h64 h160)
    (fun h161 => ctx.cL2011 (r969 m) h27 h32 h161)

theorem t14889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h32 : W32 m) (h64 : W64 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1998 (r126 m) h7 h0 h17 h79 h27)
    (fun h80 => L2002 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h32 h7 (Seeds.swap_last h17) h80)
    (fun h81 => ctx.cL1 (r1809 m) h64 h81)
    (fun h82 => ctx.cL1 (r1923 m) h17 h82)
    (fun h83 => t14888 ctx m h0 h7 h17 h27 h32 h64 h83 h125)

theorem t14890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h64 : W64 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL2012 (r26 m) (Seeds.swap_last h0) h31 h27 h17 h64)
    (fun h32 => t14889 ctx m h0 h7 h17 h27 h32 h64 h125)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL1996 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h64)
    (fun h35 => ctx.cL2011 (r3 m) h0 h17 h35)

theorem t14891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h64 : W64 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL1986 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h14 h64)
    (fun h15 => t14874 ctx m h0 h7 h15 h27 h64)
    (fun h16 => t14882 ctx m h0 h7 h16 h27 h64 h125)
    (fun h17 => t14890 ctx m h0 h7 h17 h27 h64 h125)

theorem K73 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h64 : W64 m) (h125 : W125 m) : False :=
  t14891 ctx m h0 h7 h27 h64 h125

theorem t14892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK69 (r126 m) h7 h0 h61 h27 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h62 => ctx.cL20 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h63 => ctx.cL20 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h27)
    (fun h64 => K73 ctx m h0 h7 h27 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t14893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h125 : W125 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h26 => ctx.ct14722 m h0 h7 h26 h125)
    (fun h27 => t14892 ctx m h0 h7 h27 h125)
    (fun h28 => ctx.ct14741 m h0 h7 h28 h125)
    (fun h29 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem L2034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h125 : W125 m) : False :=
  t14893 ctx m h0 h7 h125

theorem t14894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => ctx.cL1924 (r60 m) h42 h7 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1952 m h0 h7 h14 h31 h70 h81)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL1963 (r126 m) h7 h0 h83 h70 h42)

theorem t14895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h70 : W70 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t14894 ctx m h0 h7 h14 h31 h42 h70)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L2034 ctx (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h70)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL1847 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h70) h7)

theorem t14896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h42 : W42 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1355 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h70) (Seeds.swap_last h42) h7 h120)
    (fun h121 => ctx.cL2007 (r170 m) (Seeds.swap_last h7) h79 h63 h0 h121)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => ctx.cL1383 (r396 m) h79 (Seeds.swap_last h7) h42 h70 (Seeds.swap_first h124))
    (fun h125 => L2034 ctx m h0 h7 h125)

theorem t14897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1739 m h0 h7 h16 h61 h70 h126)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t14896 ctx m h0 h7 h31 h42 h63 h70 h79)
    (fun h64 => ctx.cL1998 m h0 h7 h16 h31 h64)
    (fun h65 => ctx.cL1095 (r60 m) h42 h7 h31 (Seeds.swap_first h65) (Seeds.swap_first h70))

theorem t14898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) : False :=
  branch21 m
    (fun h126 => t14897 ctx m h0 h7 h16 h31 h42 h70 h79 h126)
    (fun h127 => ctx.cL1924 (r722 m) (Seeds.swap_first h0) h16 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => L2034 ctx (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) h0)

theorem t14899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => ctx.cL2007 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h79))
    (fun h127 => ctx.cL1924 (r722 m) (Seeds.swap_first h0) h16 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL1751 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h42) (Seeds.swap_first h70) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => L2034 ctx (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) h0)

theorem t14900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL1934 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h42) (Seeds.swap_first h70) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r60 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => t14899 ctx m h0 h16 h32 h42 h70 h79 h143)

theorem t14901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h70 : W70 m) (h79 : W79 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t14898 ctx m h0 h7 h16 h31 h42 h70 h79)
    (fun h32 => t14900 ctx m h0 h7 h16 h32 h42 h70 h79)
    (fun h33 => L2034 ctx (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h70)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL1924 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h70))

theorem t14902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h70 : W70 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t14901 ctx m h0 h7 h16 h42 h70 h79)
    (fun h80 => ctx.cL1924 (r60 m) h42 h7 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1980 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 (Seeds.swap_first h0) (Seeds.swap_first h81) (Seeds.swap_first h70))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL1963 (r126 m) h7 h0 h83 h70 h42)

theorem t14903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h70 : W70 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t14895 ctx m h0 h7 h14 h42 h70)
    (fun h15 => ctx.cL1935 m h0 h7 h15 h42 h70)
    (fun h16 => t14902 ctx m h0 h7 h16 h42 h70)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L2035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h70 : W70 m) : False :=
  t14903 ctx m h0 h7 h42 h70

theorem t14904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h120 : W120 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL1923 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) h127 (Seeds.swap_first h26))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL1931 (r1592 m) (Seeds.swap_first h120) h129 h141 (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h130 => ctx.cL1983 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t14905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h120 : W120 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => L2015 ctx (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h0) (Seeds.swap_first h14) h184)
    (fun h140 => ctx.cL8 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 h184)
    (fun h141 => t14904 ctx m h0 h7 h14 h26 h120 h141 h184)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h121 : W121 m) (h126 : W126 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL1963 (r878 m) h126 h121 (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last h33))
    (fun h34 => ctx.cL1924 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h126)
    (fun h35 => L2008 ctx (r1238 m) h140 (Seeds.swap_last h126) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0))

theorem t14907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h121 : W121 m) (h140 : W140 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => t14906 ctx m h0 h7 h14 h26 h121 h126 h140 h159)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cK50 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) h159 h184 h140)
    (fun h130 => ctx.cL751 (r3758 m) (Seeds.swap_first h140) (Seeds.swap_first h130) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h159)) h121 (Seeds.swap_first h7) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t14908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h121 : W121 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.five18 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) h121)
    (fun h139 => Seeds.five22 (r2934 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h184) (Seeds.swap_first h139) (Seeds.swap_last h14))
    (fun h140 => t14907 ctx m h0 h7 h14 h26 h121 h140 h159 h184)
    (fun h141 => ctx.cL2011 (r1838 m) h141 h121 (Seeds.swap_first h184))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h121 : W121 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.five37 (r2424 m) (Seeds.swap_first h121) h184 (Seeds.swap_last h26) h157 (Seeds.swap_last h14))
    (fun h158 => Seeds.unit6 (r1256 m) h158 h121 (Seeds.swap_first h184))
    (fun h159 => t14908 ctx m h0 h7 h14 h26 h121 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t14910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => t14905 ctx m h0 h7 h14 h26 h120 h184)
    (fun h121 => t14909 ctx m h0 h7 h14 h26 h121 h184)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => L2034 ctx m h0 h7 h125)

theorem L2039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h184 : W184 m) : False :=
  t14910 ctx m h0 h7 h14 h26 h184

theorem t14911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h83 : W83 m) (h120 : W120 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1922 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h0 (Seeds.swap_first h83))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL1938 m h0 h7 h14 h27 h34)
    (fun h35 => ctx.cL592 (r1118 m) h139 (Seeds.swap_last h120) (Seeds.swap_last h27) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h35)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L2008 ctx, L1987 ctx, L2006 ctx, L2005 ctx, L2009 ctx, L2002 ctx, K73 ctx, L2034 ctx, L2035 ctx, L2039 ctx, t14911 ctx⟩

end SevenDirections.Checked.B193
