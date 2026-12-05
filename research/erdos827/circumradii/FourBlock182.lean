import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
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
import FourLabels23
import FourLabels24
import FourLabels25
import FourLabels26
import FourLabels27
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
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 183. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B182

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL431 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W82 m → W141 m → False
  cL494 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W96 m → W127 m → False
  cL319 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W32 m → W99 m → False
  cL643 : ∀ m : Model G, W0 m → W8 m → W17 m → W29 m → W124 m → W127 m → False
  cL576 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W35 m → W42 m → W97 m → False
  cL709 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W101 m → W130 m → False
  cL662 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W42 m → W97 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False
  cL493 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W123 m → False
  cL522 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W127 m → W140 m → W159 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL881 : ∀ m : Model G, W0 m → W7 m → W26 m → W127 m → W185 m → False
  cL1058 : ∀ m : Model G, W0 m → W8 m → W34 m → W63 m → W141 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  cL930 : ∀ m : Model G, W0 m → W7 m → W28 m → W81 m → W101 m → W125 m → False
  cL1024 : ∀ m : Model G, W0 m → W7 m → W29 m → W80 m → W120 m → W131 m → False
  cL760 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W66 m → W129 m → W139 m → False
  cL983 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W81 m → W120 m → False
  cL795 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W61 m → W98 m → W125 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cL1089 : ∀ m : Model G, W0 m → W7 m → W26 m → W99 m → W130 m → False
  cL1198 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → False
  cL1188 : ∀ m : Model G, W0 m → W8 m → W34 m → W98 m → W141 m → False
  cL1222 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → W139 m → False
  cL1237 : ∀ m : Model G, W0 m → W7 m → W26 m → W81 m → W101 m → W180 m → False
  cL1175 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W82 m → W120 m → False
  cL1248 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → False
  cL1402 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → False
  cL1245 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → False
  cL1429 : ∀ m : Model G, W0 m → W7 m → W34 m → W121 m → W161 m → False
  cL1280 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W67 m → W83 m → False
  cL1391 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W67 m → False
  cL1279 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W71 m → False
  cL1380 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W99 m → False
  cL1332 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W100 m → False
  cL1488 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W82 m → W125 m → False
  cL1428 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W127 m → W141 m → False
  cL1331 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W129 m → W159 m → False
  cL1266 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W80 m → W159 m → False
  cL1288 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W131 m → W138 m → False
  cL1282 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W124 m → W129 m → False
  cL1281 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W139 m → W156 m → False
  cL1471 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W65 m → W184 m → False
  cL1589 : ∀ m : Model G, W0 m → W7 m → W120 m → W128 m → W157 m → W183 m → False
  cL1302 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W67 m → W130 m → False
  cL1352 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W121 m → W126 m → False
  cL1346 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W66 m → W101 m → False
  cL1350 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W120 m → W130 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cL1671 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → False
  cL1656 : ∀ m : Model G, W0 m → W43 m → W64 m → W138 m → False
  cL1606 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W99 m → False
  cL1643 : ∀ m : Model G, W0 m → W7 m → W16 m → W138 m → W157 m → False
  cL1624 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W99 m → False
  cL1619 : ∀ m : Model G, W0 m → W7 m → W26 m → W120 m → W142 m → False
  cL1789 : ∀ m : Model G, W0 m → W7 m → W33 m → W44 m → W159 m → False
  cL1774 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W126 m → False
  cL1703 : ∀ m : Model G, W0 m → W7 m → W43 m → W99 m → W140 m → False
  cL1609 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W64 m → W82 m → False
  cL1738 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W98 m → W140 m → False
  cL1613 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W79 m → False
  cL1722 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W42 m → W69 m → False
  cL1647 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W42 m → W70 m → False
  cL1776 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W70 m → W141 m → False
  cL1731 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W79 m → W129 m → False
  cL1623 : ∀ m : Model G, W0 m → W7 m → W28 m → W69 m → W98 m → W120 m → False
  cL1682 : ∀ m : Model G, W0 m → W7 m → W28 m → W70 m → W120 m → W183 m → False
  cL1614 : ∀ m : Model G, W0 m → W7 m → W29 m → W66 m → W100 m → W180 m → False
  cL1713 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W120 m → W181 m → False
  cL1708 : ∀ m : Model G, W0 m → W7 m → W32 m → W70 m → W126 m → W141 m → False
  cL1803 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W69 m → W124 m → False
  cL1811 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W35 m → W66 m → W129 m → False
  cL1791 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W66 m → W124 m → W127 m → False
  cK76 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → False
  cL1838 : ∀ m : Model G, W0 m → W11 m → W68 m → W183 m → False
  cL1881 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → False
  cL1878 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W122 m → False
  cL1877 : ∀ m : Model G, W0 m → W7 m → W14 m → W120 m → W160 m → False
  cL1830 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W127 m → False
  cL1856 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W127 m → False
  cL1850 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W43 m → False
  cL1847 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W61 m → False
  cL1859 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W127 m → False
  cL1921 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W143 m → False
  cL1840 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W125 m → False
  cL1906 : ∀ m : Model G, W0 m → W7 m → W32 m → W66 m → W160 m → False
  cL1837 : ∀ m : Model G, W0 m → W7 m → W33 m → W97 m → W143 m → False
  cL1835 : ∀ m : Model G, W0 m → W7 m → W42 m → W68 m → W101 m → False
  ct13994 : ∀ m : Model G, W0 m → W8 m → W35 m → W61 m → W130 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL1879 : ∀ m : Model G, W0 m → W8 m → W35 m → W61 m → W130 m → False
  cL1871 : ∀ m : Model G, W0 m → W8 m → W61 m → W129 m → W140 m → False
  cL1866 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W67 m → False
  cL1831 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W67 m → False
  cL1832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W120 m → False
  cL1862 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W127 m → False
  cL1848 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W43 m → False
  cL1846 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W67 m → False
  cL1834 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W82 m → False
  cL1845 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W141 m → False
  cL1891 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W140 m → W161 m → False
  cL1880 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W46 m → False
  cL1915 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W98 m → False
  cL1876 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W157 m → False
  cL1875 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W67 m → W121 m → False
  cL1885 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W127 m → W140 m → False
  cL1836 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W97 m → False
  cL1868 : ∀ m : Model G, W0 m → W7 m → W14 m → W35 m → W42 m → W126 m → False
  cL1917 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W67 m → W123 m → False
  cL1865 : ∀ m : Model G, W0 m → W7 m → W14 m → W120 m → W129 m → W183 m → False

theorem L1879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h35 : W35 m) (h61 : W61 m) (h130 : W130 m) : False :=
  ctx.ct13994 m h0 h8 h35 h61 h130

theorem t13995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h61 : W61 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r240 m) h25 h61)
    (fun h26 => Seeds.unit0 (r390 m) (Seeds.swap_last h8) (Seeds.swap_last h26))
    (fun h27 => ctx.cL1623 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h8 (Seeds.swap_first h129) h140 h61)
    (fun h28 => ctx.cL1682 (r2880 m) (Seeds.swap_first h8) (Seeds.swap_first h28) (Seeds.swap_last h61) (Seeds.swap_last h140) h0 h129)
    (fun h29 => ctx.cK76 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_first h120) (Seeds.swap_last h8))

theorem t13996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h61 : W61 m) (h129 : W129 m) (h140 : W140 m) : False :=
  branch20 m
    (fun h120 => t13995 ctx m h0 h8 h61 h120 h129 h140)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r366 m) h8 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h124 => ctx.cL643 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h0) h129)
    (fun h125 => ctx.cL20 m h0 h8 h125)

theorem L1871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h8 : W8 m) (h61 : W61 m) (h129 : W129 m) (h140 : W140 m) : False :=
  t13996 ctx m h0 h8 h61 h129 h140

theorem t13997 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1248 m h0 h7 h26 h61)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL1791 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h129)) h81 (Seeds.swap_last h14))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL1881 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67)

theorem t13998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1835 (r396 m) h79 (Seeds.swap_last h7) h26 h67 h33)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t13997 ctx m h0 h7 h14 h26 h33 h67 h81 h129)
    (fun h82 => ctx.cL1279 (r62 m) h42 h26 h7 h33 h14 (Seeds.swap_first h82))
    (fun h83 => ctx.cL1280 m h0 h7 h14 h26 h67 h83)

theorem t13999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => t13998 ctx m h0 h7 h14 h26 h33 h42 h67 h129)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL1281 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h33 h14 (Seeds.swap_last h67))
    (fun h46 => ctx.cL1282 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h67) h7 h26)
    (fun h47 => L1879 ctx (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h129) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t14000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1847 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t13999 ctx m h0 h7 h14 h26 h33 h67 h129)
    (fun h130 => ctx.cL1302 m h0 h7 h14 h26 h33 h67 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h67 : W67 m) : False :=
  t14000 ctx m h0 h7 h14 h26 h33 h67

theorem t14001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1906 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_last h0) (Seeds.swap_last h14) (Seeds.swap_first h120))
    (fun h121 => ctx.cL1614 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h7 h33 h14 (Seeds.swap_first h67))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL1237 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h67) (Seeds.swap_last h14) (Seeds.swap_first h33))
    (fun h125 => ctx.cL1245 m h0 h7 h28 h67 h125)

theorem t14002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL1856 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h97 (Seeds.swap_last h14))
    (fun h98 => t14001 ctx m h0 h7 h14 h28 h33 h63 h67 h98)
    (fun h99 => Seeds.unit6 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL1774 (r2240 m) (Seeds.swap_last (Seeds.swap_first h67)) h100 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h14))
    (fun h101 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t14003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h67 : W67 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t14002 ctx m h0 h7 h14 h28 h33 h63 h67)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1881 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67)

theorem L1831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h67 : W67 m) : False :=
  t14003 ctx m h0 h7 h14 h28 h33 h67

theorem t14004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK61 (r126 m) h7 h0 h61 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1589 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)) h28 h120 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cK76 m h0 h7 h28 h65 h120)

theorem L1832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h120 : W120 m) : False :=
  t14004 ctx m h0 h7 h14 h28 h34 h120

theorem t14005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => ctx.cK69 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_first h127))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL639 m h0 h7 h14 h28 h34 h69)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL1619 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h71) h0 h28)

theorem L1862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h127 : W127 m) : False :=
  t14005 ctx m h0 h7 h14 h28 h34 h127

theorem t14006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1280 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h43 h35)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1703 (r1020 m) h156 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1656 (r24 m) (Seeds.swap_last h0) h43 h65 h156)

theorem t14007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => t14006 ctx m h0 h7 h14 h28 h35 h43 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five2 (r3654 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h43) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cK69 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_first h43) h161 (Seeds.swap_last h98) (Seeds.swap_last h35))

theorem t14008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1856 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) h96 h14)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t14007 ctx m h0 h7 h14 h28 h35 h43 h98)
    (fun h99 => ctx.cL1380 m h0 h7 h14 h28 h35 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem L1848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) : False :=
  t14008 ctx m h0 h7 h14 h28 h35 h43

theorem t14009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL1856 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) (Seeds.swap_last h0) h97 (Seeds.swap_last h14))
    (fun h98 => ctx.cL1198 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h28) h81)
    (fun h99 => ctx.cL1380 m h0 h7 h14 h28 h35 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t14010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1671 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h28) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t14009 ctx m h0 h7 h14 h28 h35 h63 h67 h81)
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => L1848 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h63 h83 h67)

theorem t14011 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h67 : W67 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t14010 ctx m h0 h7 h14 h28 h35 h63 h67)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL1881 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67)

theorem L1846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h67 : W67 m) : False :=
  t14011 ctx m h0 h7 h14 h28 h35 h67

theorem t14012 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1838 (r1022 m) h156 (Seeds.swap_first h124) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL1847 (r782 m) (Seeds.swap_first h42) h28 h7 h14 (Seeds.swap_last h158))
    (fun h159 => ctx.cL1803 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_first h124) (Seeds.swap_first h42) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h35))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL1921 (r1088 m) h28 (Seeds.swap_first h42) h161 (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t14013 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t14012 ctx m h7 h14 h28 h35 h42 h61 h82 h124)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.six49 (r3758 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h82)) h124 (Seeds.swap_last (Seeds.swap_first h42)))

theorem t14014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h82 : W82 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1175 m h0 h7 h28 h35 h82 h120)
    (fun h121 => ctx.cL1471 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h7) (Seeds.swap_last h82))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => t14013 ctx m h0 h7 h14 h28 h35 h42 h82 h124)
    (fun h125 => ctx.cL1488 m h0 h7 h14 h28 h82 h125)

theorem t14015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h82 : W82 m) : False :=
  branch7 m
    (fun h42 => t14014 ctx m h0 h7 h14 h28 h35 h42 h82)
    (fun h43 => L1848 ctx m h0 h7 h14 h28 h35 h43)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L1834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h82 : W82 m) : False :=
  t14015 ctx m h0 h7 h14 h28 h35 h82

theorem t14016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h83 : W83 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1837 (r1478 m) (Seeds.swap_first h66) h63 (Seeds.swap_last h14) (Seeds.swap_last h141) (Seeds.swap_first h28))
    (fun h67 => L1846 ctx m h0 h7 h14 h28 h35 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL1352 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_first h83) (Seeds.swap_first h35) (Seeds.swap_last h42) h0 h7)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t14017 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h83 : W83 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL795 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h83) h7 h61 (Seeds.swap_last h141))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t14016 ctx m h0 h7 h14 h28 h35 h42 h63 h83 h141)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL930 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h83) h28 (Seeds.swap_first h65) (Seeds.swap_last h141))

theorem t14018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h83 : W83 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL1647 (r782 m) (Seeds.swap_first h42) h28 h7 h31 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h141))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL1332 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 (Seeds.swap_last (Seeds.swap_first h42)) h141)
    (fun h34 => ctx.cL163 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h141) h28 h7)
    (fun h35 => t14017 ctx m h0 h7 h14 h28 h35 h42 h83 h141)

theorem t14019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.five13 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h141) (Seeds.swap_first h42) (Seeds.swap_last h82) h14)
    (fun h83 => t14018 ctx m h0 h7 h14 h28 h42 h83 h141)

theorem L1845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h141 : W141 m) : False :=
  t14019 ctx m h0 h7 h14 h28 h42 h141

theorem t14020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h97 : W97 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => L1866 ctx (r84 m) (Seeds.swap_last h42) h14 h31 h7 h28 (Seeds.swap_last h97))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cK61 (r782 m) (Seeds.swap_first h42) h28 h33 h161 (Seeds.swap_last h97))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cK76 (r1088 m) h28 (Seeds.swap_first h42) h161 (Seeds.swap_last h35) (Seeds.swap_first h97))

theorem t14021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL342 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h96) (Seeds.swap_first h161))
    (fun h97 => t14020 ctx m h0 h7 h14 h28 h42 h97 h161)
    (fun h98 => ctx.cL1738 m h0 h7 h14 h28 h98 h140)
    (fun h99 => ctx.cL1188 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h14 h140 h99)
    (fun h100 => ctx.cL1332 m h0 h7 h14 h28 h42 h100)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t14022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h83 : W83 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1856 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) h96 h14)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL1738 m h0 h7 h14 h28 h98 h140)
    (fun h99 => ctx.cL1188 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 h14 h140 h99)
    (fun h100 => ctx.cL832 m h0 h7 h14 h28 h83 h100)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t14023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL568 m h0 h7 h14 h28 h79 h140)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cK76 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h140 h43)
    (fun h82 => ctx.cK61 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h140) (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h83 => t14022 ctx m h0 h7 h14 h28 h43 h83 h140 h161)

theorem t14024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => t14021 ctx m h0 h7 h14 h28 h42 h140 h161)
    (fun h43 => t14023 ctx m h0 h7 h14 h28 h43 h140 h161)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem L1891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h140 : W140 m) (h161 : W161 m) : False :=
  t14024 ctx m h0 h7 h14 h28 h140 h161

theorem t14025 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1643 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_first h0) (Seeds.swap_last h120))
    (fun h121 => ctx.cL1840 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h121 h46)
    (fun h122 => ctx.cL1878 m h0 h7 h14 h33 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1428 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h46))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t14026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1847 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 h0 (Seeds.swap_first h138))
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => t14025 ctx m h0 h7 h14 h29 h33 h46 h63 h81 h138)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t14027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) : False :=
  branch23 m
    (fun h138 => t14026 ctx m h0 h7 h14 h29 h33 h46 h81 h138)
    (fun h139 => ctx.cL1402 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1613 m h0 h7 h14 h29 h33 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t14027 ctx m h0 h7 h14 h29 h33 h46 h81)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL1288 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h0))

theorem L1880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) : False :=
  t14028 ctx m h0 h7 h14 h29 h33 h46

theorem t14029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h61 : W61 m) (h98 : W98 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL1222 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h29) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139))
    (fun h140 => ctx.cL1350 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_first h29) (Seeds.swap_last h140) (Seeds.swap_first h160))
    (fun h141 => ctx.cL881 (r126 m) h7 h0 h61 h141 h160)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t14029 ctx m h0 h7 h14 h29 h33 h42 h61 h98 h160)
    (fun h62 => ctx.cL1018 (r84 m) (Seeds.swap_last h42) h14 h33 (Seeds.swap_last h98) h62 (Seeds.swap_first h160))
    (fun h63 => ctx.cL1346 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_first h29) (Seeds.swap_last h98) h63)
    (fun h64 => ctx.cL1089 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h64) (Seeds.swap_first h160))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t14031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h67 : W67 m) (h98 : W98 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL1906 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_last h0) (Seeds.swap_last h14) (Seeds.swap_first h120))
    (fun h121 => ctx.cL1731 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h161) h98 (Seeds.swap_first h129) (Seeds.swap_first h42))
    (fun h122 => ctx.cL1878 m h0 h7 h14 h33 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL1331 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_first h161) (Seeds.swap_first h124))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t14032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1731 (r84 m) (Seeds.swap_last h42) h14 h33 (Seeds.swap_first h29) (Seeds.swap_last h66) (Seeds.swap_first h161))
    (fun h67 => t14031 ctx m h0 h7 h14 h29 h33 h42 h67 h98 h129 h161)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL329 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69))
    (fun h70 => ctx.cK74 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h14)) h0 (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h71 => ctx.cL1058 (r806 m) (Seeds.swap_last (Seeds.swap_first h42)) h33 h7 (Seeds.swap_first h161) (Seeds.swap_first h71))

theorem t14033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL760 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_last h98) (Seeds.swap_first h161) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t14032 ctx m h0 h7 h14 h29 h33 h42 h98 h129 h161)
    (fun h130 => ctx.cL1811 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_first h130) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h42)) h98)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t14034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cK76 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h33))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t14030 ctx m h0 h7 h14 h29 h33 h42 h98 h160)
    (fun h161 => t14033 ctx m h0 h7 h14 h29 h33 h42 h98 h161)

theorem t14035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h98 : W98 m) : False :=
  branch7 m
    (fun h42 => t14034 ctx m h0 h7 h14 h29 h33 h42 h98)
    (fun h43 => ctx.cL1881 m h0 h7 h14 h29 h43)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => L1880 ctx m h0 h7 h14 h29 h33 h46)
    (fun h47 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem L1915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h98 : W98 m) : False :=
  t14035 ctx m h0 h7 h14 h29 h33 h98

theorem t14036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1830 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_last h157))
    (fun h43 => ctx.cL1881 m h0 h7 h14 h29 h43)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => L1880 ctx m h0 h7 h14 h29 h33 h46)
    (fun h47 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem L1876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h157 : W157 m) : False :=
  t14036 ctx m h0 h7 h14 h29 h33 h157

theorem t14037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h67 : W67 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => L1866 ctx m h0 h7 h14 h26 h33 h67)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => L1831 ctx m h0 h7 h14 h28 h33 h67)
    (fun h29 => ctx.cL983 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_first h129) h121 h7 (Seeds.swap_last (Seeds.swap_first h67)))

theorem t14038 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h67 : W67 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => ctx.cK61 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h126 h14 (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t14037 ctx m h0 h7 h14 h33 h67 h121 h129)
    (fun h130 => ctx.cK76 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L1875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h67 : W67 m) (h121 : W121 m) : False :=
  t14038 ctx m h0 h7 h14 h33 h67 h121

theorem t14039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h83 : W83 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => ctx.cL1722 m h0 h7 h14 h34 h42 h69)
    (fun h43 => L1879 ctx (r482 m) h14 (Seeds.swap_last h43) h69 h7 (Seeds.swap_last h127))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cK76 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last h45) (Seeds.swap_first h14) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1624 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h7))

theorem t14040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h69 : W69 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL431 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h34 h127)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1789 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h0 h69 h34)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t14039 ctx m h0 h7 h14 h34 h69 h83 h127 h140)

theorem t14041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch11 m
    (fun h66 => ctx.cK69 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_first h34) (Seeds.swap_first h127))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t14040 ctx m h0 h7 h14 h34 h69 h127 h140)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.six25 (r84 m) h34 (Seeds.swap_last h127) h0 (Seeds.swap_first h71) h14 (Seeds.swap_last h140))

theorem L1885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h127 : W127 m) (h140 : W140 m) : False :=
  t14041 ctx m h0 h7 h14 h34 h127 h140

theorem t14042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h83 : W83 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL520 m h0 h7 h14 h28 h42 h97 h139)
    (fun h140 => ctx.cK61 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h83) (Seeds.swap_last h140))
    (fun h141 => L1845 ctx m h0 h7 h14 h28 h42 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h69 : W69 m) (h97 : W97 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit60 (r1373 m) h159 (Seeds.swap_first h69) (Seeds.swap_first h81))
    (fun h82 => L1834 ctx m h0 h7 h14 h28 h35 h82)
    (fun h83 => t14042 ctx m h0 h7 h14 h28 h42 h83 h97)

theorem t14044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => ctx.cL1850 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last h97))
    (fun h67 => L1846 ctx m h0 h7 h14 h28 h35 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t14043 ctx m h0 h7 h14 h28 h35 h42 h69 h97 h159)
    (fun h70 => ctx.cL1847 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h70) h7)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t14045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.six5 (r1160 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h28) (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h42) (Seeds.swap_last h158))
    (fun h159 => t14044 ctx m h0 h7 h14 h28 h35 h42 h97 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cK76 (r1088 m) h28 (Seeds.swap_first h42) h161 (Seeds.swap_last h35) (Seeds.swap_first h97))

theorem t14046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL576 m h0 h7 h14 h25 h35 h42 h97)
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => ctx.cL662 m h0 h7 h14 h27 h35 h42 h97)
    (fun h28 => t14045 ctx m h0 h7 h14 h28 h35 h42 h97)
    (fun h29 => ctx.cL329 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) h42 h35)

theorem L1836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) : False :=
  t14046 ctx m h0 h7 h14 h35 h42 h97

theorem t14047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h69 : W69 m) (h82 : W82 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL1429 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) (Seeds.swap_first h126) h82 (Seeds.swap_first h139))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL494 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 (Seeds.swap_last h14) (Seeds.swap_first h126) h42)
    (fun h65 => ctx.cL1024 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t14048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h69 : W69 m) (h82 : W82 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t14047 ctx m h0 h7 h14 h35 h42 h69 h82 h126 h139)
    (fun h140 => ctx.cL1708 (r1238 m) h140 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last h69))
    (fun h141 => ctx.cK69 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h69 : W69 m) (h83 : W83 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL1222 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h83) (Seeds.swap_last h139) (Seeds.swap_last h126))
    (fun h140 => ctx.cK61 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h83) (Seeds.swap_last h140))
    (fun h141 => ctx.cL522 (r3198 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h69) (Seeds.swap_first h0))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t14050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h69 : W69 m) (h126 : W126 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1811 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) h81 h69 h0 (Seeds.swap_last h126))
    (fun h82 => t14048 ctx m h0 h7 h14 h35 h42 h69 h82 h126)
    (fun h83 => t14049 ctx m h0 h7 h14 h42 h69 h83 h126)

theorem t14051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cK76 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last h14))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t14050 ctx m h0 h7 h14 h35 h42 h69 h126)
    (fun h70 => ctx.cL1847 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h70) h7)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L1868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h126 : W126 m) : False :=
  t14051 ctx m h0 h7 h14 h35 h42 h126

theorem t14052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL493 m h0 h7 h14 h33 h42 h67 h123)
    (fun h34 => ctx.cL1859 (r24 m) (Seeds.swap_last h0) h25 h34 h42 h126)
    (fun h35 => ctx.cK76 (r2238 m) (Seeds.swap_last (Seeds.swap_first h67)) h35 (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last h14))

theorem t14053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h35 : W35 m) (h42 : W42 m) (h62 : W62 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => ctx.cL1859 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_last h98) (Seeds.swap_first h130))
    (fun h99 => ctx.cL1606 (r126 m) h7 h0 (Seeds.swap_last h14) h67 (Seeds.swap_first h99))
    (fun h100 => ctx.cL1838 (r416 m) (Seeds.swap_last h62) h100 (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h101 => ctx.cL709 m h0 h7 h14 h25 h42 h101 h130)

theorem t14054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h67 : W67 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL493 m h0 h7 h14 h33 h42 h67 h123)
    (fun h34 => Seeds.five7 (r1592 m) h123 h130 (Seeds.swap_first h25) (Seeds.swap_last h34) (Seeds.swap_first h42))
    (fun h35 => t14053 ctx m h0 h7 h14 h25 h35 h42 h62 h67 h130)

theorem t14055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h62 : W62 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => t14052 ctx m h0 h7 h14 h25 h42 h67 h123 h126)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t14054 ctx m h0 h7 h14 h25 h42 h62 h67 h123 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t14056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h123 : W123 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1248 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL1878 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h123)
    (fun h82 => ctx.cL1609 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last h123) h0 (Seeds.swap_last h14))
    (fun h83 => ctx.cL1856 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) (Seeds.swap_first h83) (Seeds.swap_first h130))

theorem t14057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL1713 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) h126 (Seeds.swap_last h64) (Seeds.swap_first h14) h7)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t14056 ctx m h0 h7 h14 h35 h42 h64 h123 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t14058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h64 : W64 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL493 m h0 h7 h14 h33 h42 h67 h123)
    (fun h34 => ctx.cL319 (r84 m) (Seeds.swap_last h42) h14 h34 h7 h25 (Seeds.swap_first h64))
    (fun h35 => t14057 ctx m h0 h7 h14 h35 h42 h64 h67 h123)

theorem t14059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t14055 ctx m h0 h7 h14 h25 h42 h62 h67 h123)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t14058 ctx m h0 h7 h14 h25 h42 h64 h67 h123)
    (fun h65 => ctx.cL1881 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67)

theorem t14060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t14059 ctx m h0 h7 h14 h25 h42 h67 h123)
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => ctx.cL1391 m h0 h7 h14 h27 h42 h67)
    (fun h28 => ctx.cL329 m h0 h7 h28 h123)
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem L1917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h42 : W42 m) (h67 : W67 m) (h123 : W123 m) : False :=
  t14060 ctx m h0 h7 h14 h42 h67 h123

theorem t14061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL1188 (r2580 m) h183 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h34 => Seeds.five36 (r204 m) (Seeds.swap_last h14) h61 (Seeds.swap_first h34) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h35 => ctx.cL1776 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) h140 (Seeds.swap_first h61) (Seeds.swap_last h35))

theorem t14062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t14061 ctx m h0 h7 h14 h61 h120 h129 h140 h157 h183)
    (fun h62 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL1859 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h183 (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => ctx.cL1266 (r3170 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h157) (Seeds.swap_last h14))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t14063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h120 : W120 m) (h129 : W129 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => L1879 ctx (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h157 => t14062 ctx m h0 h7 h14 h120 h129 h140 h157 h183)
    (fun h158 => ctx.cL89 (r1718 m) h129 (Seeds.swap_first h120) h183 (Seeds.swap_last (Seeds.swap_first h14)) h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => ctx.cL1877 m h0 h7 h14 h120 h160)
    (fun h161 => ctx.cL1840 (r1718 m) h129 (Seeds.swap_first h120) h183 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t14064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit52 (r1118 m) h139 (Seeds.swap_last h120) h129 (Seeds.swap_first h183))
    (fun h140 => t14063 ctx m h0 h7 h14 h120 h129 h140 h183)
    (fun h141 => Seeds.unit6 (r2576 m) h183 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L1865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  t14064 ctx m h0 h7 h14 h120 h129 h183

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L1879 ctx, L1871 ctx, L1866 ctx, L1831 ctx, L1832 ctx, L1862 ctx, L1848 ctx, L1846 ctx, L1834 ctx, L1845 ctx, L1891 ctx, L1880 ctx, L1915 ctx, L1876 ctx, L1875 ctx, L1885 ctx, L1836 ctx, L1868 ctx, L1917 ctx, L1865 ctx⟩

end SevenDirections.Checked.B182
