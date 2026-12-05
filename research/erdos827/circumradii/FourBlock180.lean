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

/-! Conditional deductions for the seven-point chord proof, block 181. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B180

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL26 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W126 m → W185 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL682 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W31 m → W47 m → False
  cL391 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W124 m → False
  cL671 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W124 m → W126 m → False
  cL417 : ∀ m : Model G, W0 m → W7 m → W15 m → W47 m → W71 m → W159 m → False
  cL663 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W79 m → W126 m → False
  cL683 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W80 m → W125 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL707 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W121 m → W182 m → False
  cL823 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W128 m → False
  cL1011 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W121 m → False
  cL973 : ∀ m : Model G, W0 m → W8 m → W65 m → W131 m → W142 m → False
  cL862 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W70 m → W139 m → False
  cL977 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W160 m → False
  cL978 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W83 m → W121 m → False
  cL1012 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W71 m → W124 m → False
  cL890 : ∀ m : Model G, W0 m → W7 m → W29 m → W96 m → W124 m → W142 m → False
  cL1043 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W98 m → W120 m → False
  cL950 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W47 m → W66 m → W82 m → False
  cL1013 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W70 m → W124 m → W180 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1083 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → False
  cL1111 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W81 m → W127 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1112 : ∀ m : Model G, W0 m → W7 m → W26 m → W81 m → W101 m → W140 m → False
  cL1351 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W159 m → False
  cL1513 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W185 m → False
  cL1495 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W143 m → False
  cL1446 : ∀ m : Model G, W0 m → W7 m → W32 m → W71 m → W159 m → False
  cL1429 : ∀ m : Model G, W0 m → W7 m → W34 m → W121 m → W161 m → False
  cL1425 : ∀ m : Model G, W0 m → W7 m → W45 m → W120 m → W142 m → False
  cL1487 : ∀ m : Model G, W0 m → W7 m → W47 m → W127 m → W159 m → False
  cL1488 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W82 m → W125 m → False
  cL1533 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W79 m → False
  cL1334 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W80 m → False
  cL1301 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W62 m → W160 m → False
  cL1485 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W125 m → W157 m → False
  cL1458 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W67 m → W131 m → False
  cL1450 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W123 m → W185 m → False
  cL1286 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W98 m → W159 m → False
  cL1557 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W123 m → W139 m → False
  cL1596 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W83 m → W156 m → False
  cL1451 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W63 m → W157 m → False
  cL1260 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W67 m → W120 m → False
  cL1313 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W66 m → W129 m → False
  cL1586 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W99 m → W124 m → False
  cL1568 : ∀ m : Model G, W0 m → W7 m → W29 m → W32 m → W122 m → W126 m → False
  cL1405 : ∀ m : Model G, W0 m → W7 m → W29 m → W129 m → W161 m → W182 m → False
  cL1284 : ∀ m : Model G, W0 m → W7 m → W43 m → W100 m → W124 m → W157 m → False
  cL1354 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W126 m → W185 m → False
  cL1290 : ∀ m : Model G, W0 m → W8 m → W29 m → W71 m → W80 m → W124 m → False
  cL1442 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W83 m → W120 m → False
  cL1333 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W63 m → W121 m → False
  cL1561 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W69 m → W79 m → W126 m → False
  cL1499 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W127 m → W143 m → W160 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1671 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → False
  cL1702 : ∀ m : Model G, W0 m → W11 m → W29 m → W44 m → False
  cL1606 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W99 m → False
  cL1706 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → False
  cL1643 : ∀ m : Model G, W0 m → W7 m → W16 m → W138 m → W157 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1669 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W65 m → False
  cL1705 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W161 m → False
  cL1740 : ∀ m : Model G, W0 m → W7 m → W43 m → W67 m → W129 m → False
  cL1796 : ∀ m : Model G, W0 m → W7 m → W99 m → W120 m → W156 m → False
  cL1712 : ∀ m : Model G, W0 m → W7 m → W120 m → W131 m → W143 m → False
  cL1604 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W127 m → False
  cL1722 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → False
  cL1666 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W67 m → W160 m → False
  cL1827 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W97 m → W129 m → False
  cL1823 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W129 m → W159 m → False
  cL1631 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W45 m → W120 m → False
  cL1634 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W131 m → W156 m → False
  cL1679 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W42 m → W127 m → False
  cL1769 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W130 m → W180 m → False
  cL1783 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W80 m → W131 m → False
  cL1644 : ∀ m : Model G, W0 m → W7 m → W16 m → W45 m → W63 m → W130 m → False
  cL1766 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W80 m → W131 m → False
  cL1780 : ∀ m : Model G, W0 m → W7 m → W26 m → W79 m → W125 m → W185 m → False
  cL1686 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W101 m → W141 m → False
  cK76 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → False
  cL1838 : ∀ m : Model G, W0 m → W11 m → W68 m → W183 m → False
  cL1881 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → False
  cL1830 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W127 m → False
  cL1856 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W127 m → False
  cL1850 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → False
  cL1908 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W157 m → False
  cL1847 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W61 m → False
  ct13831 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W42 m → W127 m → False
  ct13832 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W42 m → W127 m → False
  ct13837 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W32 m → W42 m → W127 m → False
  ct13839 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W35 m → W42 m → W70 m → W127 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1859 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W127 m → False
  cL1918 : ∀ m : Model G, W0 m → W7 m → W16 m → W127 m → W160 m → False
  cL1901 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → False
  cL1921 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W143 m → False
  cL1904 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → False
  cL1920 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W161 m → False
  cL1840 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W125 m → False
  cL1914 : ∀ m : Model G, W0 m → W7 m → W28 m → W127 m → W184 m → False

theorem t13840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => ctx.cK76 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h66) (Seeds.swap_last h16))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1766 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) h7 h27 (Seeds.swap_last h69))
    (fun h70 => ctx.ct13839 m h0 h7 h16 h27 h35 h42 h70 h127)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t13841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct13832 m h0 h7 h16 h31 h42 h127)
    (fun h32 => ctx.ct13837 m h0 h7 h16 h27 h32 h42 h127)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t13840 ctx m h0 h7 h16 h27 h35 h42 h127)

theorem t13842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h127 : W127 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.ct13831 m h0 h7 h16 h25 h42 h127)
    (fun h26 => ctx.cL1830 m h0 h7 h16 h26 h127)
    (fun h27 => t13841 ctx m h0 h7 h16 h27 h42 h127)
    (fun h28 => ctx.cL1856 m h0 h7 h16 h28 h127)
    (fun h29 => ctx.cL1679 m h0 h7 h16 h29 h42 h127)

theorem L1859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h127 : W127 m) : False :=
  t13842 ctx m h0 h7 h16 h42 h127

theorem t13843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => ctx.cK61 (r252 m) h31 (Seeds.swap_last h0) h66 h16 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1666 (r2360 m) (Seeds.swap_last (Seeds.swap_first h127)) h160 (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h7))
    (fun h70 => ctx.cK76 (r26 m) (Seeds.swap_last h0) h31 h16 h70 h127)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t13844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h66 : W66 m) (h101 : W101 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => ctx.cL862 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h139 => ctx.cL1450 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h139) (Seeds.swap_first h7))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six19 (r1110 m) (Seeds.swap_first h66) (Seeds.swap_last h101) (Seeds.swap_last h27) h127 (Seeds.swap_first h141) h32)
    (fun h142 => ctx.cL263 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h127) (Seeds.swap_first h160) (Seeds.swap_first h7))
    (fun h143 => ctx.cL1499 m h0 h7 h16 h66 h127 h143 h160)

theorem t13845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h66 : W66 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1043 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) h66 (Seeds.swap_first h27) (Seeds.swap_last h0) (Seeds.swap_last h7) (Seeds.swap_last h160))
    (fun h97 => ctx.cL950 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h97) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h98 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h99 => ctx.cL604 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_last h99) (Seeds.swap_first h160) (Seeds.swap_last h0))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t13844 ctx m h0 h7 h16 h27 h32 h66 h101 h127 h160)

theorem t13846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h61 : W61 m) (h66 : W66 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL1740 (r422 m) h97 (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h160))
    (fun h98 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h99 => ctx.cL604 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h66) (Seeds.swap_last h99) (Seeds.swap_first h160) (Seeds.swap_last h0))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL1881 (r272 m) h61 h66 (Seeds.swap_last h0) h101 (Seeds.swap_last h32))

theorem t13847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h66 : W66 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13846 ctx m h0 h7 h16 h32 h61 h66 h127 h160)
    (fun h62 => ctx.cL1301 m h0 h7 h16 h29 h62 h160)
    (fun h63 => L1859 ctx (r1478 m) (Seeds.swap_first h66) h63 h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h32))
    (fun h64 => ctx.cL977 m h0 h7 h16 h29 h64 h160)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t13848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h66 : W66 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL505 (r24 m) (Seeds.swap_last h0) h25 h7 h127 h160)
    (fun h26 => ctx.cL1830 m h0 h7 h16 h26 h127)
    (fun h27 => t13845 ctx m h0 h7 h16 h27 h32 h66 h127 h160)
    (fun h28 => ctx.cL1856 m h0 h7 h16 h28 h127)
    (fun h29 => t13847 ctx m h0 h7 h16 h29 h32 h66 h127 h160)

theorem t13849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => t13848 ctx m h0 h7 h16 h32 h66 h127 h160)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cK76 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h127) (Seeds.swap_last h69) (Seeds.swap_first h0))
    (fun h70 => ctx.cK61 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_first h70) (Seeds.swap_last h127) (Seeds.swap_last h0))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t13850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t13843 ctx m h0 h7 h16 h31 h127 h160)
    (fun h32 => t13849 ctx m h0 h7 h16 h32 h127 h160)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem L1918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h127 : W127 m) (h160 : W160 m) : False :=
  t13850 ctx m h0 h7 h16 h127 h160

theorem t13851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1827 (r272 m) h61 h66 (Seeds.swap_last h0) (Seeds.swap_first h27) (Seeds.swap_last h44) (Seeds.swap_last h124))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL1011 (r126 m) h7 h0 h68 h44 h124)
    (fun h69 => ctx.cL1908 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) (Seeds.swap_first h27) (Seeds.swap_last h44))
    (fun h70 => ctx.cL1013 m h0 h7 h27 h44 h70 h124 h180)
    (fun h71 => ctx.cL1012 m h0 h7 h27 h44 h71 h124)

theorem t13852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h124 : W124 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => t13851 ctx m h0 h7 h27 h44 h61 h124 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => ctx.cL1838 (r3920 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h27))
    (fun h184 => Seeds.unit60 (r1323 m) h44 h61 (Seeds.swap_first h184))
    (fun h185 => ctx.cL1513 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 (Seeds.swap_last h185))

theorem t13853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h61 : W61 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL1702 (r1116 m) h139 (Seeds.swap_first h7) (Seeds.swap_first h44) (Seeds.swap_last h27))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t13852 ctx m h0 h7 h27 h44 h61 h124 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t13854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13853 ctx m h0 h7 h27 h44 h61 h124)
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => ctx.cL1669 m h0 h7 h27 h44 h65)

theorem L1901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h44 : W44 m) (h124 : W124 m) : False :=
  t13854 ctx m h0 h7 h27 h44 h124

theorem t13855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1596 (r722 m) (Seeds.swap_first h0) h15 h34 h28 (Seeds.swap_first h143) (Seeds.swap_last h96))
    (fun h97 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h98 => ctx.cL20 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => ctx.cL1631 (r558 m) (Seeds.swap_last h80) (Seeds.swap_last h43) (Seeds.swap_first h101) (Seeds.swap_first h15) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t13856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t13855 ctx m h0 h15 h28 h34 h43 h80 h143)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h34 : W34 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1722 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h34 h15 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h143))
    (fun h43 => t13856 ctx m h0 h7 h15 h28 h34 h43 h143)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h71 : W71 m) (h96 : W96 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1286 (r782 m) (Seeds.swap_first h42) h28 h7 h143 (Seeds.swap_last h126) (Seeds.swap_first h71))
    (fun h127 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cK76 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL1351 (r3768 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h7)

theorem t13859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h96 : W96 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1712 (r1478 m) (Seeds.swap_first h66) h63 (Seeds.swap_last h96) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1838 (r1086 m) h28 h7 h34 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t13858 ctx m h0 h7 h17 h28 h34 h42 h71 h96 h143)

theorem t13860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h66 : W66 m) (h96 : W96 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1856 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h79 h0 (Seeds.swap_last h96))
    (fun h80 => ctx.cK61 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h42) (Seeds.swap_first h7))
    (fun h81 => ctx.cL1446 (r3192 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h65)) h96 h0)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h65 : W65 m) (h96 : W96 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => t13860 ctx m h0 h7 h17 h28 h34 h42 h65 h66 h96 h143)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1838 (r1086 m) h28 h7 h34 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.five0 (r3420 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h96 : W96 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13859 ctx m h0 h7 h17 h28 h34 h42 h63 h96 h143)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t13861 ctx m h0 h7 h17 h28 h34 h42 h65 h96 h143)

theorem t13863 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => ctx.cL978 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 h42 (Seeds.swap_last h63) (Seeds.swap_first h156) (Seeds.swap_last h66))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL663 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_first h66) (Seeds.swap_first h159))
    (fun h160 => Seeds.unit72 (r2859 m) h66 (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h79) (Seeds.swap_last h160) (Seeds.swap_first h63))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t13864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => t13863 ctx m h7 h28 h34 h42 h63 h66 h79 h101 h124 h143)
    (fun h67 => ctx.cL1850 (r126 m) h7 h0 h17 h79 h67)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1838 (r1086 m) h28 h7 h34 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL890 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) h101 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h71) (Seeds.swap_first h34))

theorem t13865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1856 (r170 m) (Seeds.swap_last h7) h79 h63 h17 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL1561 (r782 m) (Seeds.swap_first h42) h28 h7 (Seeds.swap_last (Seeds.swap_first h17)) h143 (Seeds.swap_last h121) (Seeds.swap_last h79))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t13864 ctx m h0 h7 h17 h28 h34 h42 h63 h79 h101 h124 h143)
    (fun h125 => ctx.cL823 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h143 (Seeds.swap_last h34))

theorem t13866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) (h101 : W101 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1557 (r782 m) (Seeds.swap_first h42) h28 h7 h143 h101 (Seeds.swap_last h61))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13865 ctx m h0 h7 h17 h28 h34 h42 h63 h79 h101 h143)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1333 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h101 (Seeds.swap_first h28) h17 (Seeds.swap_last h143))

theorem t13867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h71 : W71 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1286 (r782 m) (Seeds.swap_first h42) h28 h7 h143 (Seeds.swap_last h126) (Seeds.swap_first h71))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => ctx.cK76 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL1351 (r3768 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h7)

theorem t13868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h81 : W81 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1823 (r1920 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h42) (Seeds.swap_last h156))
    (fun h67 => Seeds.unit60 (r2057 m) h67 h42 (Seeds.swap_first h156))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1838 (r1086 m) h28 h7 h34 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t13867 ctx m h0 h7 h17 h28 h34 h42 h71 h143 h156)

theorem t13869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h81 : W81 m) (h101 : W101 m) (h126 : W126 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1429 (r1920 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h34) (Seeds.swap_last h159))
    (fun h67 => ctx.cK76 (r1638 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h17) (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_last h34))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1838 (r1086 m) h28 h7 h34 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL1568 (r3432 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h159)) h42 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h71))

theorem t13870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h81 : W81 m) (h101 : W101 m) (h143 : W143 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => t13869 ctx m h0 h7 h17 h28 h34 h42 h81 h101 h126 h143 h159)
    (fun h127 => ctx.cL707 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 (Seeds.swap_last h143) h127 h42 (Seeds.swap_first h159))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit60 (r629 m) h81 h129 (Seeds.swap_first h159))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL1351 (r3768 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h7)

theorem t13871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h81 : W81 m) (h101 : W101 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t13868 ctx m h0 h7 h17 h28 h34 h42 h81 h143 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => t13870 ctx m h0 h7 h17 h28 h34 h42 h81 h101 h143 h159)
    (fun h160 => ctx.cL147 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 (Seeds.swap_last h143) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t13872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h101 : W101 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t13866 ctx m h0 h7 h17 h28 h34 h42 h79 h101 h143)
    (fun h80 => ctx.cK61 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h42) (Seeds.swap_first h7))
    (fun h81 => t13871 ctx m h0 h7 h17 h28 h34 h42 h81 h101 h143)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => t13862 ctx m h0 h7 h17 h28 h34 h42 h96 h143)
    (fun h97 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h98 => ctx.cL20 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h34) (Seeds.swap_first h28))
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t13872 ctx m h0 h7 h17 h28 h34 h42 h101 h143)

theorem t13874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1908 (r126 m) h7 h0 h17 h80 h180)
    (fun h181 => ctx.cL890 (r3416 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h181)) h156 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => ctx.cK61 (r3176 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h183) (Seeds.swap_last h143) (Seeds.swap_first h156) h129)
    (fun h184 => ctx.cL1619 (r432 m) (Seeds.swap_last h43) (Seeds.swap_last h80) (Seeds.swap_last h7) h143 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t13875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h66 : W66 m) (h80 : W80 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => L1918 ctx (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_first h43))
    (fun h121 => ctx.cL1706 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h121) h34)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t13874 ctx m h0 h7 h17 h28 h34 h43 h66 h80 h124 h129 h143 h156)
    (fun h125 => ctx.cL823 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h143 (Seeds.swap_last h34))

theorem t13876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h129 : W129 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => t13875 ctx m h0 h7 h17 h28 h34 h43 h66 h80 h129 h143 h156)
    (fun h67 => ctx.cL1643 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL1838 (r1086 m) h28 h7 h34 (Seeds.swap_first h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cK76 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t13877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.five35 (r992 m) h126 (Seeds.swap_last h28) (Seeds.swap_last h17) (Seeds.swap_first h43) (Seeds.swap_first h80))
    (fun h127 => ctx.cL1260 (r3842 m) (Seeds.swap_first h17) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h127) (Seeds.swap_first h34) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => t13876 ctx m h0 h7 h17 h28 h34 h43 h80 h129 h143 h156)
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL1351 (r3768 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h7)

theorem t13878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t13877 ctx m h0 h7 h17 h28 h34 h43 h80 h143 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL1425 (r558 m) (Seeds.swap_last h80) (Seeds.swap_last h43) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => ctx.cL1458 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) h143 (Seeds.swap_first h17))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t13879 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h120 : W120 m) (h127 : W127 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL288 (r3392 m) h143 (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h160 => ctx.cL1458 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) h143 (Seeds.swap_first h17))
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t13880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t13879 ctx m h7 h17 h28 h34 h43 h120 h127 h143)
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => L1918 ctx (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_first h43))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => ctx.cL1351 (r3768 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h7)

theorem t13881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => t13880 ctx m h0 h7 h17 h28 h34 h43 h120 h143)
    (fun h121 => ctx.cL1706 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h121) h34)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.six25 (r390 m) (Seeds.swap_first h81) (Seeds.swap_last h143) h43 h17 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => ctx.cL823 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h143 (Seeds.swap_last h34))

theorem t13882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t13878 ctx m h0 h7 h17 h28 h34 h43 h80 h143)
    (fun h81 => t13881 ctx m h0 h7 h17 h28 h34 h43 h81 h143)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h34 : W34 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => t13873 ctx m h0 h7 h17 h28 h34 h42 h143)
    (fun h43 => t13882 ctx m h0 h7 h17 h28 h34 h43 h143)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t13884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => t13857 ctx m h0 h7 h15 h28 h34 h143)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => t13883 ctx m h0 h7 h17 h28 h34 h143)

theorem L1921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h143 : W143 m) : False :=
  t13884 ctx m h0 h7 h28 h34 h143

theorem L1904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) : False :=
  ctx.cK76 m h0 h7 h28 h65 h120

theorem t13885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1290 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h14) (Seeds.swap_first h161) (Seeds.swap_last h28) (Seeds.swap_first h67))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cK61 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) (Seeds.swap_first h14))
    (fun h130 => ctx.cL1313 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h28) (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit72 (r661 m) (Seeds.swap_first h28) h131 (Seeds.swap_last h161) (Seeds.swap_last h67) h42)

theorem t13886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cK76 (r1088 m) h28 (Seeds.swap_first h42) h161 (Seeds.swap_last h35) (Seeds.swap_first h97))
    (fun h98 => t13885 ctx m h0 h14 h28 h35 h42 h63 h67 h98 h161)
    (fun h99 => ctx.cL1606 (r126 m) h7 h0 (Seeds.swap_last h14) h67 (Seeds.swap_first h99))
    (fun h100 => ctx.cL1485 (r782 m) (Seeds.swap_first h42) h28 h7 h161 (Seeds.swap_first h100) (Seeds.swap_last h67))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t13887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13886 ctx m h0 h7 h14 h28 h35 h42 h63 h67 h161)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1881 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67)

theorem t13888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t13887 ctx m h0 h7 h14 h28 h35 h42 h67 h161)
    (fun h15 => ctx.cL1908 (r782 m) (Seeds.swap_first h42) h28 h7 h15 (Seeds.swap_last h67))
    (fun h16 => ctx.cL1644 (r1202 m) h16 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h161) h7 (Seeds.swap_last h67))
    (fun h17 => ctx.cL329 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t13889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.five2 (r768 m) h28 (Seeds.swap_first h0) h32 h161)
    (fun h33 => ctx.cL1442 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h161) h67)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t13888 ctx m h0 h7 h28 h35 h42 h67 h161)

theorem t13890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t13889 ctx m h0 h7 h28 h42 h67 h161)
    (fun h43 => ctx.cL1643 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h67))
    (fun h44 => ctx.cL1705 m h0 h7 h28 h44 h161)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL1796 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h67) h28 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem L1920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h67 : W67 m) (h161 : W161 m) : False :=
  t13890 ctx m h0 h7 h28 h67 h161

theorem t13891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h125 : W125 m) (h130 : W130 m) (h139 : W139 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1769 (r26 m) (Seeds.swap_last h0) h31 h28 h7 h125 (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => ctx.cL1783 (r1884 m) (Seeds.swap_last h181) (Seeds.swap_last h82) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h156))
    (fun h182 => Seeds.five13 (r2000 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cK76 (r2552 m) h125 (Seeds.swap_first h156) (Seeds.swap_last h185) (Seeds.swap_last h130) (Seeds.swap_first h139))

theorem t13892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h125 : W125 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => t13891 ctx m h0 h7 h15 h28 h31 h71 h82 h125 h130 h139 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => L1920 ctx (r1160 m) (Seeds.swap_last h139) (Seeds.swap_last h158) (Seeds.swap_first h125) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL1780 (r126 m) h7 h0 h61 h31 (Seeds.swap_last (Seeds.swap_first h125)) h160)
    (fun h161 => ctx.cL417 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h161))

theorem t13893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t13892 ctx m h0 h7 h15 h28 h31 h61 h71 h82 h125 h130 h139)
    (fun h140 => ctx.cL973 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140) (Seeds.swap_last h82))
    (fun h141 => ctx.cL637 (r126 m) h7 h0 h61 h71 h141)
    (fun h142 => ctx.cL1671 (r126 m) h7 h0 h71 h142)
    (fun h143 => Seeds.unit60 (r649 m) h71 h125 (Seeds.swap_first h143))

theorem t13894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1083 (r170 m) (Seeds.swap_last h7) h79 h61 (Seeds.swap_first h15) (Seeds.swap_first h71))
    (fun h80 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t13893 ctx m h0 h7 h15 h28 h31 h61 h71 h82 h125 h130)
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t13895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t13894 ctx m h0 h7 h15 h28 h31 h61 h71 h125 h130)
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t13896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL121 (r26 m) (Seeds.swap_last h0) h31 h28 h14 h71 h125)
    (fun h15 => t13895 ctx m h0 h7 h15 h28 h31 h61 h71 h125)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => ctx.cL1405 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_first h31) (Seeds.swap_last h17) h71)

theorem t13897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1847 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 h0 (Seeds.swap_first h138))
    (fun h139 => ctx.cL1451 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h7))
    (fun h140 => ctx.cL143 (r3192 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h71)) h0)
    (fun h141 => ctx.cL637 (r126 m) h7 h0 h61 h71 h141)
    (fun h142 => ctx.cL1671 (r126 m) h7 h0 h71 h142)
    (fun h143 => Seeds.unit60 (r649 m) h71 h125 (Seeds.swap_first h143))

theorem t13898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h71 : W71 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1354 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h126)) h7 (Seeds.swap_last h125))
    (fun h127 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => ctx.cL1284 (r2478 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h71) (Seeds.swap_first h61) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h7))
    (fun h130 => t13897 ctx m h0 h7 h14 h33 h61 h71 h81 h125 h130)
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t13899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL682 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h79 h71)
    (fun h80 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => t13898 ctx m h0 h7 h14 h28 h33 h61 h71 h81 h125)
    (fun h82 => ctx.cL1488 m h0 h7 h14 h28 h82 h125)
    (fun h83 => Seeds.unit60 (r1368 m) h125 h71 h83)

theorem t13900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1586 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h125) h61 (Seeds.swap_last h33))
    (fun h127 => ctx.cL165 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) h127 h71)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => ctx.cL1856 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t13901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL86 (r1034 m) (Seeds.swap_last h33) h158 (Seeds.swap_last h28) h7 h71 (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t13900 ctx m h0 h7 h17 h28 h33 h61 h71 h125 h160)
    (fun h161 => Seeds.unit59 (r1543 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h7) (Seeds.swap_last h125) h17 h61)

theorem t13902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t13899 ctx m h0 h7 h14 h28 h33 h61 h71 h125)
    (fun h15 => ctx.cL1671 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h125)) h33)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => t13901 ctx m h0 h7 h17 h28 h33 h61 h71 h125)

theorem t13903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h61 : W61 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t13896 ctx m h0 h7 h28 h31 h61 h71 h125)
    (fun h32 => ctx.cL683 (r126 m) h7 h0 h61 h71 h32 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h33 => t13902 ctx m h0 h7 h28 h33 h61 h71 h125)
    (fun h34 => ctx.cL258 (r126 m) h7 h0 h61 h71 h34 (Seeds.swap_last (Seeds.swap_first h125)))
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t13904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13903 ctx m h0 h7 h28 h61 h71 h125)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L1840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h125 : W125 m) : False :=
  t13904 ctx m h0 h7 h28 h71 h125

theorem t13905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL1634 (r26 m) (Seeds.swap_last h0) h31 h28 h14 h124 (Seeds.swap_last h138))
    (fun h15 => Seeds.unit83 (r2862 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h127)) h184 (Seeds.swap_first h158) (Seeds.swap_last h124))
    (fun h16 => ctx.cL1856 m h0 h7 h16 h28 h127)
    (fun h17 => ctx.cL1533 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)) h184 (Seeds.swap_first h0) (Seeds.swap_last h17))

theorem t13906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t13905 ctx m h0 h7 h28 h31 h124 h127 h138 h158 h184)
    (fun h32 => ctx.cL26 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL1334 (r1262 m) h158 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h138) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t13907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1838 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h184) (Seeds.swap_first h138))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t13906 ctx m h0 h7 h28 h63 h124 h127 h138 h158 h184)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => L1840 ctx (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h158) (Seeds.swap_first h0))

theorem t13908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h143 : W143 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL707 (r4112 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h124) (Seeds.swap_first h0))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL1686 (r1262 m) h158 (Seeds.swap_last h127) (Seeds.swap_first h143) (Seeds.swap_first h124) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL1495 m h0 h7 h28 h70 h143)
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t13909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t13907 ctx m h0 h7 h28 h124 h127 h138 h158 h184)
    (fun h139 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit6 (r1046 m) (Seeds.swap_last h127) (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cK76 (r1262 m) h158 (Seeds.swap_last h127) (Seeds.swap_first h142) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h143 => t13908 ctx m h0 h7 h28 h124 h127 h143 h158 h184)

theorem t13910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL1111 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_first h124) (Seeds.swap_first h43) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h44 => ctx.cL1112 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL1604 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) h127 (Seeds.swap_first h184) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1487 m h0 h7 h47 h127 h159)

theorem t13911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL1111 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_first h124) (Seeds.swap_first h43) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h44 => ctx.cL1112 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL1222 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL1487 m h0 h7 h47 h127 h159)

theorem t13912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t13910 ctx m h0 h7 h28 h124 h127 h138 h159 h184)
    (fun h139 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit6 (r1046 m) (Seeds.swap_last h127) (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => t13911 ctx m h0 h7 h28 h124 h127 h142 h159 h184)
    (fun h143 => ctx.cK61 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t13913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h124 : W124 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t13909 ctx m h0 h7 h28 h124 h127 h158 h184)
    (fun h159 => t13912 ctx m h0 h7 h28 h124 h127 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL329 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)))

theorem t13914 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h61 : W61 m) (h125 : W125 m) (h127 : W127 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cK61 (r1262 m) h158 (Seeds.swap_last h127) (Seeds.swap_last h138) h125 (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h139 => ctx.cL20 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit6 (r1046 m) (Seeds.swap_last h127) (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h141 => ctx.cK76 (r1040 m) (Seeds.swap_last h127) h158 h125 h141 h184)
    (fun h142 => Seeds.five0 (r482 m) h7 h61 (Seeds.swap_first h142) (Seeds.swap_first h184))
    (fun h143 => Seeds.unit6 (r2720 m) (Seeds.swap_last h184) h125 (Seeds.swap_first h143))

theorem t13915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h127 : W127 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t13914 ctx m h7 h61 h125 h127 h158 h184)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cK74 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t13916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h125 : W125 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t13915 ctx m h0 h7 h28 h125 h127 h158 h184)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL671 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h127))

theorem t13917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL391 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h28) h184)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t13913 ctx m h0 h7 h28 h124 h127 h184)
    (fun h125 => t13916 ctx m h0 h7 h28 h125 h127 h184)

theorem L1914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h127 : W127 m) (h184 : W184 m) : False :=
  t13917 ctx m h0 h7 h28 h127 h184

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1859 ctx, L1918 ctx, L1901 ctx, L1921 ctx, L1904 ctx, L1920 ctx, L1840 ctx, L1914 ctx⟩

end SevenDirections.Checked.B180
