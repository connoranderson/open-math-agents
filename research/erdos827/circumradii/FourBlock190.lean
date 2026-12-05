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
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 191. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B190

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL472 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W129 m → W138 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL978 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W83 m → W121 m → False
  cL798 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W143 m → W182 m → False
  cL790 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W121 m → W141 m → False
  cL795 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W61 m → W98 m → W125 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1081 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1127 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W63 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1325 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → False
  cL1335 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W81 m → False
  cL1579 : ∀ m : Model G, W0 m → W7 m → W27 m → W81 m → W100 m → False
  cL1528 : ∀ m : Model G, W0 m → W7 m → W28 m → W96 m → W125 m → False
  cL1380 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W99 m → False
  cL1258 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W71 m → W121 m → False
  cL1464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W100 m → W129 m → False
  cL1288 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W131 m → W138 m → False
  cL1510 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W68 m → False
  cL1511 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W71 m → W121 m → False
  cL1512 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W129 m → W185 m → False
  cL1503 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W83 m → W121 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1626 : ∀ m : Model G, W0 m → W7 m → W26 m → W125 m → W180 m → False
  cL1771 : ∀ m : Model G, W0 m → W7 m → W33 m → W71 m → W101 m → False
  cL1740 : ∀ m : Model G, W0 m → W7 m → W43 m → W67 m → W129 m → False
  cL1693 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W69 m → W139 m → False
  cL1699 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W80 m → False
  cL1676 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W66 m → W120 m → False
  cL1670 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W120 m → W183 m → False
  cL1877 : ∀ m : Model G, W0 m → W7 m → W14 m → W120 m → W160 m → False
  cL1847 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W61 m → False
  cL1840 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W125 m → False
  cL1902 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W120 m → False
  cL1890 : ∀ m : Model G, W0 m → W7 m → W35 m → W121 m → W128 m → False
  cL1886 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W140 m → False
  cL1845 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W141 m → False
  cL1868 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W126 m → False
  cL1893 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W63 m → W66 m → False
  cL1895 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W66 m → W138 m → False
  cL1884 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W69 m → W138 m → False
  cL1910 : ∀ m : Model G, W0 m → W7 m → W16 m → W80 m → W123 m → W141 m → False
  cL1924 : ∀ m : Model G, W0 m → W8 m → W61 m → False
  cL1931 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → False
  cL1944 : ∀ m : Model G, W0 m → W7 m → W47 m → W123 m → False
  cL1938 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → False
  cL1923 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W130 m → False
  cL1937 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → False
  cL1951 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → False
  cL1950 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W100 m → False
  cL1947 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W159 m → False
  cL1934 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W83 m → False
  cL1943 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W180 m → False
  cL1935 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → False
  cL1966 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W71 m → False
  cL1955 : ∀ m : Model G, W0 m → W7 m → W16 m → W125 m → W130 m → False
  cL1925 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W79 m → False
  cL1930 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W125 m → False
  cL1979 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W185 m → False
  cL1942 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W125 m → False
  cL1962 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W125 m → False
  cL1926 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W139 m → False
  cL1927 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → False
  cL1932 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W120 m → False
  cL1972 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W125 m → False
  cL1983 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W131 m → False
  cL1929 : ∀ m : Model G, W0 m → W7 m → W28 m → W81 m → W127 m → False
  cL1945 : ∀ m : Model G, W0 m → W7 m → W28 m → W97 m → W158 m → False
  cL1982 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W128 m → False
  cL1959 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W129 m → False
  cL1978 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W70 m → False
  cL1964 : ∀ m : Model G, W0 m → W7 m → W29 m → W79 m → W141 m → False
  cL1969 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W124 m → False
  cL1973 : ∀ m : Model G, W0 m → W7 m → W29 m → W120 m → W128 m → False
  cL1936 : ∀ m : Model G, W0 m → W7 m → W34 m → W42 m → W99 m → False
  cL1970 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W160 m → False
  cL1963 : ∀ m : Model G, W0 m → W7 m → W35 m → W46 m → W66 m → False
  cL1975 : ∀ m : Model G, W0 m → W7 m → W35 m → W121 m → W138 m → False
  cL1946 : ∀ m : Model G, W0 m → W7 m → W35 m → W128 m → W183 m → False
  cL1948 : ∀ m : Model G, W0 m → W7 m → W35 m → W128 m → W185 m → False
  cL1980 : ∀ m : Model G, W0 m → W7 m → W42 m → W125 m → W141 m → False
  cL1957 : ∀ m : Model G, W0 m → W7 m → W47 m → W138 m → W159 m → False
  cL1954 : ∀ m : Model G, W0 m → W7 m → W122 m → W129 m → W143 m → False
  cL1968 : ∀ m : Model G, W0 m → W7 m → W125 m → W129 m → W139 m → False
  cL1956 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W120 m → False
  cL1974 : ∀ m : Model G, W0 m → W8 m → W16 m → W63 m → W159 m → False
  cL1977 : ∀ m : Model G, W0 m → W8 m → W17 m → W99 m → W139 m → False
  cL1961 : ∀ m : Model G, W0 m → W8 m → W35 m → W46 m → W63 m → False
  cL1976 : ∀ m : Model G, W0 m → W8 m → W98 m → W123 m → W142 m → False
  cL1922 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W42 m → W63 m → False
  cL1952 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W81 m → False
  cL1928 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W130 m → W160 m → False
  cL1940 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W141 m → False
  cL1933 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1941 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W141 m → False
  cL1958 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W46 m → W129 m → False
  cL1981 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W129 m → W141 m → False
  cL1939 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W63 m → False
  cL1965 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W46 m → W121 m → False
  cL1967 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W63 m → W121 m → False
  cK65 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W125 m → False

theorem t14601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h122 : W122 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL795 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h83) h7 h61 (Seeds.swap_last h141))
    (fun h62 => ctx.cL1925 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 h62 (Seeds.swap_last h42))
    (fun h63 => ctx.cL329 (r126 m) h7 h0 h63 h122)
    (fun h64 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t14602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) (h159 : W159 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1335 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 h129 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h83))
    (fun h121 => ctx.cL798 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h83) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h159)) h121)
    (fun h122 => t14601 ctx m h0 h7 h14 h35 h42 h66 h83 h122 h141)
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL1980 m h0 h7 h42 h125 h141)

theorem t14603 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL3 (r2366 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141))
    (fun h157 => ctx.cL20 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h141) (Seeds.swap_first h129))
    (fun h158 => ctx.cL1288 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) h7 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => t14602 ctx m h0 h7 h14 h35 h42 h66 h83 h129 h141 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL20 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t14604 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => t14603 ctx m h0 h7 h14 h35 h42 h66 h83 h129 h141)
    (fun h67 => ctx.cL1924 (r2 m) h0 h14 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL1847 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h70) h7)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t14605 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1868 m h0 h7 h14 h35 h42 h126)
    (fun h127 => ctx.cL1955 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_last h141) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t14604 ctx m h0 h7 h14 h35 h42 h83 h129 h141)
    (fun h130 => ctx.cL1924 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h35) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t14606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cK69 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_first h141))
    (fun h83 => t14605 ctx m h0 h7 h14 h35 h42 h83 h141)

theorem L1941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h141 : W141 m) : False :=
  t14606 ctx m h0 h7 h14 h35 h42 h141

theorem t14607 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h70 : W70 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => ctx.cL472 m h0 h7 h35 h46 h129 h138)
    (fun h139 => ctx.cL1198 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h14) h129 h7)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL1902 (r1758 m) (Seeds.swap_last h129) (Seeds.swap_last h70) (Seeds.swap_first h0) (Seeds.swap_last h141) (Seeds.swap_last h35))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1963 m h0 h7 h35 h46 h66)
    (fun h67 => ctx.cL1924 (r2 m) h0 h14 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t14607 ctx m h0 h7 h14 h35 h46 h70 h129)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L1958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h46 : W46 m) (h129 : W129 m) : False :=
  t14608 ctx m h0 h7 h14 h35 h46 h129

theorem t14609 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h42 : W42 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1931 (r1592 m) (Seeds.swap_first h120) h129 h141 (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h121 => ctx.cL978 (r3408 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h184)) h42 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL1980 m h0 h7 h42 h125 h141)

theorem t14610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => t14609 ctx m h0 h7 h14 h26 h42 h83 h129 h141 h184)
    (fun h27 => ctx.cL1930 (r84 m) (Seeds.swap_last h42) h14 h7 h27 (Seeds.swap_first h141))
    (fun h28 => ctx.cL1845 m h0 h7 h14 h28 h42 h141)
    (fun h29 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))

theorem t14611 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h83 : W83 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL1699 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h183 => Seeds.unit6 (r2576 m) h183 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h184 => t14610 ctx m h0 h7 h14 h42 h83 h129 h141 h184)
    (fun h185 => ctx.cL1626 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h141) (Seeds.swap_first h185))

theorem t14612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL1972 (r1878 m) (Seeds.swap_last h141) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h129) (Seeds.swap_first h42))
    (fun h83 => t14611 ctx m h0 h7 h14 h42 h83 h129 h141)

theorem L1981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h129 : W129 m) (h141 : W141 m) : False :=
  t14612 ctx m h0 h7 h14 h42 h129 h141

theorem t14613 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h101 : W101 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit52 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h79 h45)
    (fun h80 => ctx.cL1702 (r3636 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h35))
    (fun h81 => ctx.cL1947 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 h101)
    (fun h82 => Seeds.five20 (r918 m) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h45) h82 (Seeds.swap_last h65))
    (fun h83 => ctx.cL1579 (r246 m) h25 (Seeds.swap_last h0) h65 h15 h83)

theorem t14614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h35 : W35 m) (h65 : W65 m) (h101 : W101 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1910 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h101) h35 (Seeds.swap_last h7) h42)
    (fun h43 => ctx.cL1890 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h65)) h43 h25)
    (fun h44 => ctx.cL28 (r24 m) (Seeds.swap_last h0) h25 h7 h44 h65)
    (fun h45 => t14613 ctx m h0 h7 h15 h25 h35 h45 h65 h101)
    (fun h46 => ctx.cL1924 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h101))
    (fun h47 => ctx.cL1931 m h0 h7 h25 h47)

theorem t14615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h65 : W65 m) (h101 : W101 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => ctx.cL455 (r722 m) (Seeds.swap_first h0) h15 h7 h32 h65 (Seeds.swap_first h101))
    (fun h33 => ctx.cL506 (r2168 m) (Seeds.swap_first h25) (Seeds.swap_first h33) (Seeds.swap_last h101) h7 h15)
    (fun h34 => ctx.cL360 (r2526 m) h65 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h101) (Seeds.swap_last h34) (Seeds.swap_last h7))
    (fun h35 => t14614 ctx m h0 h7 h15 h25 h35 h65 h101)

theorem L1949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h65 : W65 m) (h101 : W101 m) : False :=
  t14615 ctx m h0 h7 h15 h25 h65 h101

theorem t14616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1893 m h0 h7 h15 h26 h63 h66)
    (fun h67 => ctx.cL1528 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h121) (Seeds.swap_last h15))
    (fun h68 => ctx.cL1886 (r3654 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h35) (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h26))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t14617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL1890 m h0 h7 h35 h121 h128)
    (fun h129 => ctx.cL1895 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h15))
    (fun h130 => t14616 ctx m h0 h7 h15 h26 h35 h63 h121 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t14618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1893 m h0 h7 h15 h26 h63 h66)
    (fun h67 => ctx.cL1258 (r722 m) (Seeds.swap_first h0) h15 h7 (Seeds.swap_last h35) h125 h67)
    (fun h68 => ctx.cL1886 (r3654 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h35) (Seeds.swap_last h0) (Seeds.swap_first h63) (Seeds.swap_last h26))
    (fun h69 => ctx.cL20 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15))
    (fun h70 => ctx.cL1966 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h70 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t14619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK61 m h0 h7 h26 h63 h120)
    (fun h121 => t14617 ctx m h0 h7 h15 h26 h35 h63 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t14618 ctx m h0 h7 h15 h26 h35 h63 h125)

theorem L1939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) : False :=
  t14619 ctx m h0 h7 h15 h26 h35 h63

theorem t14620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cL1740 (r852 m) h15 (Seeds.swap_first h0) h121 h46 h80)
    (fun h81 => ctx.cL20 (r1212 m) h46 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r924 m) (Seeds.swap_last h15) (Seeds.swap_last h46) (Seeds.swap_last h82))
    (fun h83 => ctx.cL1934 m h0 h7 h15 h26 h83)

theorem t14621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h121 : W121 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t14620 ctx m h0 h7 h15 h26 h46 h121 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL1959 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) (Seeds.swap_last h15) h7 (Seeds.swap_first h26))

theorem L1965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h46 : W46 m) (h121 : W121 m) : False :=
  t14621 ctx m h0 h7 h15 h26 h46 h121

theorem t14622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h67 : W67 m) (h100 : W100 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h26 => ctx.cL1464 m h0 h7 h16 h26 h100 h129)
    (fun h27 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h28 => ctx.cL1966 (r2654 m) h100 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h29 => L1965 ctx (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h100 (Seeds.swap_last h0) h29 (Seeds.swap_last (Seeds.swap_first h129)))

theorem t14623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h67 : W67 m) (h100 : W100 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t14622 ctx m h0 h7 h16 h32 h67 h100 h129)
    (fun h33 => ctx.cL1929 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) h7 h100)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L1971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h67 : W67 m) (h100 : W100 m) (h129 : W129 m) : False :=
  t14623 ctx m h0 h7 h16 h67 h100 h129

theorem t14624 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL1877 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h182 h29 (Seeds.swap_last h32))
    (fun h183 => ctx.cL1670 (r3302 m) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h184 => ctx.cL1926 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t14625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => t14624 ctx m h7 h16 h29 h32 h63 h124 h129 h143 h156)
    (fun h33 => ctx.cL1771 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h7 h124 (Seeds.swap_first h143))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r2113 m) (Seeds.swap_last h143) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t14626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1945 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h129) h143)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => t14625 ctx m h0 h7 h16 h29 h63 h124 h129 h143 h156)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t14627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => ctx.cL790 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h28)) h129 (Seeds.swap_last h16))
    (fun h29 => t14626 ctx m h0 h7 h16 h29 h124 h129 h143 h156)

theorem t14628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t14627 ctx m h0 h7 h16 h124 h129 h143 h156)
    (fun h157 => ctx.cL1962 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h129))
    (fun h158 => ctx.cL126 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h124) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h159 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => ctx.cL290 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160) h129 (Seeds.swap_last h16))
    (fun h161 => ctx.cL20 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem L1953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) : False :=
  t14628 ctx m h0 h7 h16 h124 h129 h143

theorem t14629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1884 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h63) (Seeds.swap_last h0) h83 h125)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL312 m h0 h7 h26 h83 h98 h125)
    (fun h99 => ctx.cL1380 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h83 (Seeds.swap_first h99))
    (fun h100 => ctx.cL36 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h46 h100)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t14630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1924 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL1503 m h0 h7 h26 h46 h63 h83 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t14629 ctx m h0 h7 h14 h26 h46 h63 h83 h125)

theorem t14631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t14630 ctx m h0 h7 h14 h26 h46 h63 h83)
    (fun h15 => ctx.cL1127 m h0 h7 h15 h26 h46 h63)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL1961 (r24 m) (Seeds.swap_last h0) h26 h17 h46 (Seeds.swap_first h63))

theorem L1960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h83 : W83 m) : False :=
  t14631 ctx m h0 h7 h26 h46 h63 h83

theorem t14632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) : False :=
  branch11 m
    (fun h66 => ctx.cL659 (r1478 m) (Seeds.swap_first h66) h63 h0 (Seeds.swap_first h121) (Seeds.swap_first h46))
    (fun h67 => ctx.cL1924 (r2 m) h0 h14 h67)
    (fun h68 => ctx.cL1510 m h0 h7 h26 h46 h63 h68)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL1512 (r1688 m) h63 (Seeds.swap_last h70) h0 (Seeds.swap_first h121) (Seeds.swap_last h26) (Seeds.swap_first h46))
    (fun h71 => ctx.cL1511 m h0 h7 h26 h46 h71 h121)

theorem t14633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t14632 ctx m h0 h7 h14 h26 h46 h63 h121)
    (fun h15 => ctx.cL1127 m h0 h7 h15 h26 h46 h63)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL1961 (r24 m) (Seeds.swap_last h0) h26 h17 h46 (Seeds.swap_first h63))

theorem L1967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h121 : W121 m) : False :=
  t14633 ctx m h0 h7 h26 h46 h63 h121

theorem t14634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h100 : W100 m) (h125 : W125 m) (h147 : W147 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1928 (r28 m) (Seeds.swap_last h0) h37 h26 h7 h125 h147)
    (fun h38 => ctx.cL28 (r87 m) (Seeds.swap_last h42) h32 h26 h38 (Seeds.swap_first h100))
    (fun h39 => ctx.cL1929 (r127 m) h7 h0 h63 h39 h147)
    (fun h40 => ctx.cL1930 (r1 m) h0 h7 h26 h40 h125)
    (fun h41 => ctx.cL1931 (r63 m) h42 h26 h32 h41)

theorem t14635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1676 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 h140 (Seeds.swap_first h144) h42)
    (fun h145 => ctx.cL1926 (r1 m) h0 h7 h26 h63 h145)
    (fun h146 => ctx.cL1927 (r1237 m) h140 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7) h146)
    (fun h147 => t14634 ctx m h0 h7 h26 h32 h42 h63 h100 h125 h147)
    (fun h148 => ctx.cL1932 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h82 h148 h42)
    (fun h149 => ctx.cL1932 (r3297 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h181) (Seeds.swap_last h161) (Seeds.swap_last h149) (Seeds.swap_first h129))

theorem t14636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1761 m) (Seeds.swap_last h129) (Seeds.swap_last h180))
    (fun h181 => t14635 ctx m h0 h7 h15 h26 h32 h42 h63 h82 h100 h125 h129 h140 h161 h181)
    (fun h182 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2577 m) (Seeds.swap_last h125) h183)
    (fun h184 => ctx.cL20 (r2577 m) (Seeds.swap_last h125) (Seeds.swap_last h184) (Seeds.swap_last h140))
    (fun h185 => ctx.cL1 (r3441 m) (Seeds.swap_last h161) (Seeds.swap_last h185))

theorem t14637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r3973 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26))
    (fun h157 => ctx.cL20 (r3061 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL1 (r1281 m) (Seeds.swap_last h140) (Seeds.swap_last h158))
    (fun h159 => ctx.cL1 (r2553 m) h125 h159)
    (fun h160 => ctx.cL1924 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) h160)
    (fun h161 => t14636 ctx m h0 h7 h15 h26 h32 h42 h63 h82 h100 h125 h129 h140 h161)

theorem t14638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r915 m) (Seeds.swap_last h15) (Seeds.swap_last h138))
    (fun h139 => ctx.cL1924 (r805 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_last h139))
    (fun h140 => t14637 ctx m h0 h7 h15 h26 h32 h42 h63 h82 h100 h125 h129 h140)
    (fun h141 => ctx.cL0 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) h141)
    (fun h142 => ctx.cL20 (r61 m) h42 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL20 (r2439 m) (Seeds.swap_first h129) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t14639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h82 : W82 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1 (r913 m) (Seeds.swap_last h15) (Seeds.swap_last h126))
    (fun h127 => ctx.cL0 (r277 m) h67 (Seeds.swap_last h0) (Seeds.swap_first h127))
    (fun h128 => ctx.cL0 (r27 m) (Seeds.swap_last h0) h32 (Seeds.swap_last h128))
    (fun h129 => t14638 ctx m h0 h7 h15 h26 h32 h42 h63 h82 h100 h125 h129)
    (fun h130 => ctx.cL20 (r27 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => ctx.cL1933 (r62 m) h42 h26 h7 h15 (Seeds.swap_last h0) (Seeds.swap_first h131))

theorem t14640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h82 : W82 m) (h125 : W125 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r321 m) (Seeds.swap_last h67) (Seeds.swap_last h96))
    (fun h97 => ctx.cL329 (r2199 m) (Seeds.swap_first h67) (Seeds.swap_first h63) h97 h82)
    (fun h98 => ctx.cL20 (r3687 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63))
    (fun h99 => ctx.cL20 (r2535 m) h99 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h100 => t14639 ctx m h0 h7 h15 h26 h32 h42 h63 h67 h82 h100 h125)
    (fun h101 => ctx.cL20 (r4095 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t14641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL1925 m h0 h7 h26 h32 h79)
    (fun h80 => ctx.cL1924 (r61 m) h42 h7 (Seeds.swap_last h80))
    (fun h81 => ctx.cL20 (r805 m) (Seeds.swap_last (Seeds.swap_first h42)) h15 (Seeds.swap_first h81))
    (fun h82 => t14640 ctx m h0 h7 h15 h26 h32 h42 h63 h67 h82 h125)
    (fun h83 => ctx.cL1934 m h0 h7 h15 h26 h83)

theorem t14642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1924 (r27 m) (Seeds.swap_last h0) h32 h66)
    (fun h67 => t14641 ctx m h0 h7 h15 h26 h32 h42 h63 h67 h125)
    (fun h68 => ctx.cL1 (r529 m) (Seeds.swap_last h32) (Seeds.swap_last h68))
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => ctx.cL1935 m h0 h7 h15 h42 h70)
    (fun h71 => ctx.cL1936 (r62 m) h42 h26 h15 (Seeds.swap_last h0) (Seeds.swap_first h71))

theorem t14643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r81 m) (Seeds.swap_last h30) (Seeds.swap_last h42))
    (fun h31 => ctx.cL1923 (r26 m) (Seeds.swap_last h0) h31 h26 h15 h125)
    (fun h32 => t14642 ctx m h0 h7 h15 h26 h32 h42 h63 h125)
    (fun h33 => ctx.cL1937 (r62 m) h42 h26 h7 h33 h15)
    (fun h34 => ctx.cL1938 (r62 m) h42 h26 h7 h34 h15)
    (fun h35 => L1939 ctx m h0 h7 h15 h26 h35 h63)

theorem t14644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r75 m) (Seeds.swap_last h12) (Seeds.swap_last h42))
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => ctx.cL1922 m h0 h7 h14 h26 h42 h63)
    (fun h15 => t14643 ctx m h0 h7 h15 h26 h42 h63 h125)
    (fun h16 => ctx.cL1940 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h0) (Seeds.swap_first h125))
    (fun h17 => L1941 ctx (r62 m) h42 h26 h7 (Seeds.swap_first h17) (Seeds.swap_last h0) (Seeds.swap_first h125))

theorem t14645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h21 : W21 m) (h26 : W26 m) (h38 : W38 m) (h45 : W45 m) (h48 : W48 m) (h106 : W106 m) (h109 : W109 m) : False :=
  branch28 m
    (fun h168 => ctx.cL1943 (r371 m) h26 h48 (Seeds.swap_first h45) h106 (Seeds.swap_last h168))
    (fun h169 => ctx.cL1944 (r4693 m) (Seeds.swap_first h106) (Seeds.swap_last (Seeds.swap_first h38)) (Seeds.swap_last h169) (Seeds.swap_last h26))
    (fun h170 => ctx.cL1945 (r725 m) (Seeds.swap_first h0) h21 h38 h170 h109)
    (fun h171 => ctx.cL1946 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h106) h38 h171)
    (fun h172 => ctx.cL1947 (r69 m) h48 h26 h45 h38 (Seeds.swap_first h172))
    (fun h173 => ctx.cL1948 (r2889 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h106) h38 h173)

theorem t14646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h21 : W21 m) (h26 : W26 m) (h38 : W38 m) (h45 : W45 m) (h48 : W48 m) (h63 : W63 m) (h73 : W73 m) (h88 : W88 m) (h106 : W106 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r347 m) (Seeds.swap_last h73) (Seeds.swap_last h108))
    (fun h109 => t14645 ctx m h0 h21 h26 h38 h45 h48 h106 h109)
    (fun h110 => ctx.cL1 (r653 m) (Seeds.swap_last h38) h110)
    (fun h111 => L1949 ctx (r69 m) h48 h26 h45 h38 (Seeds.swap_first h106) h111)
    (fun h112 => ctx.cL18 (r1691 m) h63 h88 h112)
    (fun h113 => ctx.cL1950 (r69 m) h48 h26 h45 h38 (Seeds.swap_first h113))

theorem t14647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h21 : W21 m) (h26 : W26 m) (h38 : W38 m) (h45 : W45 m) (h48 : W48 m) (h63 : W63 m) (h73 : W73 m) (h88 : W88 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r345 m) (Seeds.swap_last h73) (Seeds.swap_last h102))
    (fun h103 => ctx.cL329 (r2205 m) (Seeds.swap_first h73) (Seeds.swap_first h63) h103 h88)
    (fun h104 => ctx.cL20 (r4407 m) (Seeds.swap_last (Seeds.swap_first h104)) (Seeds.swap_first h88) (Seeds.swap_first h63))
    (fun h105 => ctx.cL20 (r2541 m) h105 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h88)))
    (fun h106 => t14646 ctx m h0 h21 h26 h38 h45 h48 h63 h73 h88 h106)
    (fun h107 => ctx.cL20 (r4815 m) (Seeds.swap_first h107) (Seeds.swap_last (Seeds.swap_first h88)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t14648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h26 : W26 m) (h38 : W38 m) (h45 : W45 m) (h48 : W48 m) (h63 : W63 m) (h73 : W73 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL1925 (r1 m) h0 h7 h26 h38 h85)
    (fun h86 => ctx.cL1924 (r67 m) h48 h7 (Seeds.swap_last h86))
    (fun h87 => ctx.cL18 (r1581 m) (Seeds.swap_first h21) h87 h45)
    (fun h88 => t14647 ctx m h0 h21 h26 h38 h45 h48 h63 h73 h88)
    (fun h89 => ctx.cL1934 (r1 m) h0 h7 h21 h26 h89)

theorem t14649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h26 : W26 m) (h38 : W38 m) (h45 : W45 m) (h48 : W48 m) (h63 : W63 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1924 (r29 m) (Seeds.swap_last h0) h38 h72)
    (fun h73 => t14648 ctx m h0 h7 h21 h26 h38 h45 h48 h63 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1935 (r1 m) h0 h7 h21 h48 h76)
    (fun h77 => ctx.cL1936 (r68 m) h48 h26 h21 (Seeds.swap_last h0) (Seeds.swap_first h77))

theorem t14650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h21 : W21 m) (h26 : W26 m) (h45 : W45 m) (h48 : W48 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r105 m) (Seeds.swap_last h36) (Seeds.swap_last h48))
    (fun h37 => ctx.cL1923 (r28 m) (Seeds.swap_last h0) h37 h26 h21 h125)
    (fun h38 => t14649 ctx m h0 h7 h21 h26 h38 h45 h48 h63)
    (fun h39 => ctx.cL1937 (r68 m) h48 h26 h7 h39 h21)
    (fun h40 => ctx.cL1938 (r68 m) h48 h26 h7 h40 h21)
    (fun h41 => L1939 ctx (r1 m) h0 h7 h21 h26 h41 h63)

theorem t14651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h48 : W48 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r99 m) (Seeds.swap_last h18) (Seeds.swap_last h48))
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1922 (r1 m) h0 h7 h20 h26 h48 h63)
    (fun h21 => t14650 ctx m h0 h7 h21 h26 h45 h48 h63 h125)
    (fun h22 => ctx.cL1940 (r68 m) h48 h26 h7 h22 (Seeds.swap_last h0) (Seeds.swap_first h125))
    (fun h23 => L1941 ctx (r68 m) h48 h26 h7 (Seeds.swap_first h23) (Seeds.swap_last h0) (Seeds.swap_first h125))

theorem t14652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h41 : W41 m) (h45 : W45 m) (h52 : W52 m) (h55 : W55 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => L1953 ctx (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last h52) h31 h55 (Seeds.swap_last h41))
    (fun h32 => ctx.cL1 (r491 m) h32 h55)
    (fun h33 => ctx.cL1954 (r3015 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h33 h55 (Seeds.swap_last h41))
    (fun h34 => ctx.cL1955 (r3731 m) (Seeds.swap_first h34) (Seeds.swap_first h55) (Seeds.swap_last h45) (Seeds.swap_last h41) h26)
    (fun h35 => ctx.cL20 (r3621 m) (Seeds.swap_first h55) (Seeds.swap_first h35) (Seeds.swap_first h41))

theorem t14653 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h20 : W20 m) (h26 : W26 m) (h41 : W41 m) (h45 : W45 m) (h52 : W52 m) (h132 : W132 m) (h147 : W147 m) : False :=
  branch9 m
    (fun h54 => ctx.cL1934 (r838 m) (Seeds.swap_last (Seeds.swap_first h54)) h52 h20 h45 (Seeds.swap_first h147))
    (fun h55 => t14652 ctx m h0 h26 h41 h45 h52 h55)
    (fun h56 => ctx.cL1 (r605 m) h20 h56)
    (fun h57 => ctx.cL1924 (r1097 m) h45 (Seeds.swap_last h52) h57)
    (fun h58 => ctx.cL1 (r1337 m) h52 h58)
    (fun h59 => ctx.cL1956 (r4321 m) (Seeds.swap_first h20) (Seeds.swap_first h41) (Seeds.swap_first h59) (Seeds.swap_last h132) h0)

theorem t14654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h26 : W26 m) (h41 : W41 m) (h45 : W45 m) (h52 : W52 m) (h85 : W85 m) (h132 : W132 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r945 m) (Seeds.swap_last h132) (Seeds.swap_last h144))
    (fun h145 => ctx.cL20 (r627 m) (Seeds.swap_last h20) (Seeds.swap_last h85) (Seeds.swap_last h145))
    (fun h146 => ctx.cL1 (r1393 m) (Seeds.swap_last h52) (Seeds.swap_last h146))
    (fun h147 => t14653 ctx m h0 h20 h26 h41 h45 h52 h132 h147)
    (fun h148 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h149 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))

theorem t14655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h26 : W26 m) (h41 : W41 m) (h45 : W45 m) (h52 : W52 m) (h85 : W85 m) : False :=
  branch22 m
    (fun h132 => t14654 ctx m h0 h7 h20 h26 h41 h45 h52 h85 h132)
    (fun h133 => ctx.cL1957 (r2382 m) (Seeds.swap_last (Seeds.swap_first h133)) (Seeds.swap_last h41) (Seeds.swap_last h26) h52 (Seeds.swap_first h7))
    (fun h134 => ctx.cL0 (r5 m) h0 h20 h134)
    (fun h135 => L1958 ctx (r1 m) h0 h7 h20 h41 h52 h135)
    (fun h136 => ctx.cL1924 (r4321 m) (Seeds.swap_first h20) (Seeds.swap_first h41) (Seeds.swap_first h136))
    (fun h137 => ctx.cL20 (r5 m) h0 h20 h137)

theorem t14656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h26 : W26 m) (h45 : W45 m) (h52 : W52 m) (h85 : W85 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1951 (r1 m) h0 h7 h20 h37 h85)
    (fun h38 => ctx.cL1 (r601 m) h20 h38)
    (fun h39 => ctx.cL1952 (r127 m) h7 h0 (Seeds.swap_last h20) h85 h52 h39)
    (fun h40 => ctx.cL1 (r1329 m) h40 h52)
    (fun h41 => t14655 ctx m h0 h7 h20 h26 h41 h45 h52 h85)

theorem t14657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h20 : W20 m) (h26 : W26 m) (h45 : W45 m) (h52 : W52 m) (h63 : W63 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => t14656 ctx m h0 h7 h20 h26 h45 h52 h85)
    (fun h86 => ctx.cL1 (r627 m) (Seeds.swap_last h20) h86)
    (fun h87 => ctx.cL1959 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h87 (Seeds.swap_last h20) h52 (Seeds.swap_first h45))
    (fun h88 => ctx.cL20 (r1493 m) (Seeds.swap_last (Seeds.swap_first h7)) h88 h52)
    (fun h89 => L1960 ctx (r1 m) h0 h7 h26 h52 h63 h89)

theorem t14658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h52 : W52 m) (h63 : W63 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => t14657 ctx m h0 h7 h20 h26 h45 h52 h63)
    (fun h21 => ctx.cL1127 (r1 m) h0 h7 h21 h26 h52 h63)
    (fun h22 => ctx.cL1 (r1323 m) h22 h52)
    (fun h23 => ctx.cL1961 (r25 m) (Seeds.swap_last h0) h26 h23 h52 (Seeds.swap_first h63))

theorem t14659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch8 m
    (fun h48 => t14651 ctx m h0 h7 h26 h45 h48 h63 h125)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1942 (r1 m) h0 h7 h26 h50 h125)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => t14658 ctx m h0 h7 h26 h45 h52 h63)
    (fun h53 => ctx.cL1962 (r1 m) h0 h7 h26 h53 h125)

theorem t14660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h98 : W98 m) (h108 : W108 m) (h126 : W126 m) (h156 : W156 m) : False :=
  branch9 m
    (fun h54 => ctx.cL18 (r93 m) h54 h108 (Seeds.swap_last h156))
    (fun h55 => ctx.cL1964 (r2365 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h108) (Seeds.swap_first h55))
    (fun h56 => L1965 ctx (r3661 m) (Seeds.swap_first h98) (Seeds.swap_first h35) h108 (Seeds.swap_first h46) (Seeds.swap_last h56) (Seeds.swap_last h26))
    (fun h57 => ctx.cL1 (r1217 m) h46 h57)
    (fun h58 => ctx.cL1966 (r334 m) h108 h98 h35 (Seeds.swap_last h26) (Seeds.swap_first h58))
    (fun h59 => ctx.cL1956 (r3601 m) (Seeds.swap_first h14) (Seeds.swap_first h35) h59 (Seeds.swap_last h126) h0)

theorem t14661 (ctx : Inputs G) (m : Model G) (h14 : W14 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h112 : W112 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1693 (r1691 m) h63 (Seeds.swap_first h72) (Seeds.swap_last h70) h184 h79 h112)
    (fun h73 => ctx.cL1926 (r3625 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h126)) h73)
    (fun h74 => ctx.cL1968 (r4379 m) (Seeds.swap_last (Seeds.swap_first h74)) (Seeds.swap_first h112) h70 (Seeds.swap_first h63) h98)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL20 (r4701 m) (Seeds.swap_first h112) (Seeds.swap_last (Seeds.swap_first h76)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h77 => ctx.cL1 (r2771 m) h77 h112)

theorem t14662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch18 m
    (fun h108 => t14660 ctx m h0 h14 h26 h35 h46 h98 h108 h126 h156)
    (fun h109 => ctx.cL1 (r545 m) h98 h109)
    (fun h110 => L1967 ctx (r3625 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_first h35) (Seeds.swap_last h110) (Seeds.swap_last (Seeds.swap_first h126)) h0)
    (fun h111 => ctx.cL1 (r2645 m) h35 h111)
    (fun h112 => t14661 ctx m h14 h35 h63 h70 h79 h98 h112 h126 h184)
    (fun h113 => ctx.cL1902 (r3891 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h184) (Seeds.swap_last h79) (Seeds.swap_last h113) h63)

theorem t14663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h184 : W184 m) (h207 : W207 m) : False :=
  branch12 m
    (fun h72 => ctx.cL1970 (r3317 m) (Seeds.swap_last (Seeds.swap_first h99)) h207 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h79)) h72)
    (fun h73 => L1971 ctx (r2411 m) (Seeds.swap_first h63) (Seeds.swap_first h73) (Seeds.swap_last h70) h99 h207 h79)
    (fun h74 => ctx.cL1972 (r1 m) h0 h7 h26 h74 h125)
    (fun h75 => ctx.cL1 (r1691 m) h63 h75)
    (fun h76 => ctx.cL1973 (r3891 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h184) (Seeds.swap_last h79) h63 (Seeds.swap_last h76))
    (fun h77 => ctx.cL1974 (r1689 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h77) h79 h207)

theorem t14664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h99 : W99 m) (h156 : W156 m) (h209 : W209 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1975 (r3253 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h209) h35 (Seeds.swap_first h37))
    (fun h38 => ctx.cL1976 (r3735 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h209) h26 h38)
    (fun h39 => ctx.cL1977 (r2303 m) (Seeds.swap_first h39) (Seeds.swap_last h35) (Seeds.swap_last h26) (Seeds.swap_first h209) h46)
    (fun h40 => ctx.cL1978 (r2365 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h40) h209)
    (fun h41 => ctx.cL1932 (r2667 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h99) (Seeds.swap_last h41) (Seeds.swap_first h46))

theorem t14665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch34 m
    (fun h204 => ctx.cL1 (r2597 m) (Seeds.swap_last h99) h204)
    (fun h205 => ctx.cL1 (r2729 m) (Seeds.swap_last h184) h205)
    (fun h206 => ctx.cL1969 (r2931 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h46) h206 h35)
    (fun h207 => t14663 ctx m h0 h7 h26 h63 h70 h79 h99 h125 h184 h207)
    (fun h208 => L1967 ctx (r2553 m) h125 (Seeds.swap_first h156) (Seeds.swap_last h184) h208 h126 (Seeds.swap_first h141))
    (fun h209 => t14664 ctx m h0 h26 h35 h46 h99 h156 h209)

theorem t14666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1924 (r2223 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_last h184))
    (fun h97 => ctx.cL1 (r441 m) (Seeds.swap_last h79) (Seeds.swap_last h97))
    (fun h98 => t14662 ctx m h0 h14 h26 h35 h46 h63 h70 h79 h98 h126 h156 h184)
    (fun h99 => t14665 ctx m h0 h7 h26 h35 h46 h63 h70 h79 h99 h125 h126 h141 h156 h184)
    (fun h100 => ctx.cL0 (r1689 m) h63 (Seeds.swap_last h70) h100)
    (fun h101 => ctx.cL20 (r1689 m) h63 (Seeds.swap_last h70) (Seeds.swap_last h101))

theorem t14667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1924 (r1641 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 (Seeds.swap_last h180))
    (fun h181 => ctx.cL1 (r1881 m) (Seeds.swap_last h141) (Seeds.swap_last h181))
    (fun h182 => ctx.cL1 (r1971 m) (Seeds.swap_last h70) h182)
    (fun h183 => ctx.cL1 (r2577 m) (Seeds.swap_last h125) h183)
    (fun h184 => t14666 ctx m h0 h7 h14 h26 h35 h46 h63 h70 h79 h125 h126 h141 h156 h184)
    (fun h185 => ctx.cL1979 m h0 h7 h26 h35 h185)

theorem t14668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t14667 ctx m h0 h7 h14 h26 h35 h46 h63 h70 h79 h125 h126 h141 h156)
    (fun h157 => ctx.cL0 (r1641 m) (Seeds.swap_last (Seeds.swap_first h126)) h141 (Seeds.swap_last h157))
    (fun h158 => ctx.cL1 (r1275 m) (Seeds.swap_last h46) (Seeds.swap_last h158))
    (fun h159 => ctx.cL1 (r2553 m) h125 h159)
    (fun h160 => ctx.cL1 (r2667 m) (Seeds.swap_last h35) h160)
    (fun h161 => ctx.cL1924 (r3159 m) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h125)) h161)

theorem t14669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => ctx.cL20 (r507 m) (Seeds.swap_last h14) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => t14668 ctx m h0 h7 h14 h26 h35 h46 h63 h70 h79 h125 h126 h141)
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => t14669 ctx m h0 h7 h14 h26 h35 h46 h63 h70 h79 h125 h126)
    (fun h127 => ctx.cL1957 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last h26) h46 (Seeds.swap_first h7))
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => L1958 ctx m h0 h7 h14 h35 h46 h129)
    (fun h130 => ctx.cL1924 (r3601 m) (Seeds.swap_first h14) (Seeds.swap_first h35) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r3 m) h0 h14 h131)

theorem t14671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1963 m h0 h7 h35 h46 h66)
    (fun h67 => ctx.cL1924 (r3 m) h0 h14 h67)
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => ctx.cL1 (r1689 m) h63 h69)
    (fun h70 => t14670 ctx m h0 h7 h14 h26 h35 h46 h63 h70 h79 h125)
    (fun h71 => ctx.cL1 (r2641 m) h35 h71)

theorem t14672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1951 m h0 h7 h14 h31 h79)
    (fun h32 => ctx.cL1 (r481 m) h14 h32)
    (fun h33 => ctx.cL1952 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h46 h33)
    (fun h34 => ctx.cL1 (r1209 m) h34 h46)
    (fun h35 => t14671 ctx m h0 h7 h14 h26 h35 h46 h63 h79 h125)

theorem t14673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h48 : W48 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r905 m) h138 h144)
    (fun h145 => ctx.cL1926 (r1 m) h0 h7 h26 h63 h145)
    (fun h146 => ctx.cL1840 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h146 h46)
    (fun h147 => ctx.cL1980 (r1813 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) h147 (Seeds.swap_last (Seeds.swap_first h46)) h48)
    (fun h148 => ctx.cL20 (r67 m) h48 h7 (Seeds.swap_first h148))
    (fun h149 => L1981 ctx (r68 m) h48 h26 h7 (Seeds.swap_last h0) h149 (Seeds.swap_first h125))

theorem t14674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h52 : W52 m) (h63 : W63 m) (h81 : W81 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1325 (r21 m) h18 h7 h14 h52 h46)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL210 (r3603 m) (Seeds.swap_first h14) (Seeds.swap_first h46) h7 h20 h52)
    (fun h21 => ctx.cL1127 (r1 m) h0 h7 h21 h26 h52 h63)
    (fun h22 => ctx.cL1 (r1323 m) h22 h52)
    (fun h23 => ctx.cL1983 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h23 h52)

theorem t14675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h138 : W138 m) : False :=
  branch8 m
    (fun h48 => t14673 ctx m h0 h7 h14 h26 h46 h48 h63 h81 h125 h138)
    (fun h49 => ctx.cL1 (r371 m) h26 h49)
    (fun h50 => ctx.cL1982 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h46 (Seeds.swap_last h50))
    (fun h51 => ctx.cL1959 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h46 (Seeds.swap_first h51))
    (fun h52 => t14674 ctx m h0 h7 h14 h26 h46 h52 h63 h81)
    (fun h53 => ctx.cL1962 (r1 m) h0 h7 h26 h53 h125)

theorem t14676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch23 m
    (fun h138 => t14675 ctx m h0 h7 h14 h26 h46 h63 h81 h125 h138)
    (fun h139 => ctx.cL1081 (r3733 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)) h7)
    (fun h140 => ctx.cL1 (r1273 m) (Seeds.swap_last h46) (Seeds.swap_last h140))
    (fun h141 => ctx.cL1 (r1873 m) (Seeds.swap_last h81) (Seeds.swap_last h141))
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => t14672 ctx m h0 h7 h14 h26 h46 h63 h79 h125)
    (fun h80 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h81 => t14676 ctx m h0 h7 h14 h26 h46 h63 h81 h125)
    (fun h82 => ctx.cL20 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => L1960 ctx m h0 h7 h26 h46 h63 h83)

theorem t14678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => ctx.cL1 (r3 m) h0 h12)
    (fun h13 => ctx.cL1 (r129 m) h7 h13)
    (fun h14 => t14677 ctx m h0 h7 h14 h26 h46 h63 h125)
    (fun h15 => ctx.cL1127 m h0 h7 h15 h26 h46 h63)
    (fun h16 => ctx.cL1 (r1203 m) h16 h46)
    (fun h17 => ctx.cL1961 (r24 m) (Seeds.swap_last h0) h26 h17 h46 (Seeds.swap_first h63))

theorem t14679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => t14644 ctx m h0 h7 h26 h42 h63 h125)
    (fun h43 => ctx.cL1 (r369 m) h26 h43)
    (fun h44 => ctx.cL1942 m h0 h7 h26 h44 h125)
    (fun h45 => t14659 ctx m h0 h7 h26 h45 h63 h125)
    (fun h46 => t14678 ctx m h0 h7 h26 h46 h63 h125)
    (fun h47 => ctx.cL1962 m h0 h7 h26 h47 h125)

theorem K65 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h125 : W125 m) : False :=
  t14679 ctx m h0 h7 h26 h63 h125

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1941 ctx, L1958 ctx, L1981 ctx, L1939 ctx, L1965 ctx, L1967 ctx, K65 ctx⟩

end SevenDirections.Checked.B190
