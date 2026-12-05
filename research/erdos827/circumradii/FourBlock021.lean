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

/-! Conditional deductions for the seven-point chord proof, block 22. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B21

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL5 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W183 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  ct1702 : ∀ m : Model G, W0 m → W7 m → W15 m → W43 m → W80 m → W185 m → False
  ct1704 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W43 m → W82 m → W129 m → W139 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL113 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W123 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL304 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W43 m → W83 m → False
  ct1783 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W64 m → W130 m → False

theorem t1705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h129 : W129 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL36 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h43) h129 h31)
    (fun h32 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.ct1704 m h0 h7 h15 h28 h35 h43 h82 h129 h139 h185)

theorem t1706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL14 (r434 m) (Seeds.swap_last h43) h96 (Seeds.swap_first h82) (Seeds.swap_first h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.six49 (r1208 m) h65 (Seeds.swap_first h82) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h96) (Seeds.swap_first h130))

theorem t1707 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h100 : W100 m) (h130 : W130 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five13 (r4044 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h32 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t1708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h130 : W130 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t1706 ctx m h0 h7 h28 h43 h82 h96 h130 h139)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit72 (r697 m) h15 (Seeds.swap_first h185) (Seeds.swap_last h139) (Seeds.swap_last h98) h7)
    (fun h99 => ctx.cL243 (r852 m) h15 (Seeds.swap_first h0) h130 h43 h99)
    (fun h100 => t1707 ctx m h0 h7 h15 h28 h100 h130 h139 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1709 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h43 : W43 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit72 (r697 m) h15 (Seeds.swap_first h185) (Seeds.swap_last h139) (Seeds.swap_last h98) h7)
    (fun h99 => Seeds.unit6 (r2522 m) h99 (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h100 => Seeds.unit100 (r478 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h31) (Seeds.swap_last h0) (Seeds.swap_last h185))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h131 : W131 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1709 ctx m h0 h7 h15 h31 h43 h139 h185)
    (fun h32 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit66 (r507 m) h28 (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL20 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h128 => Seeds.unit60 (r600 m) h28 h128 h185)
    (fun h129 => t1705 ctx m h0 h7 h15 h28 h43 h82 h129 h139 h185)
    (fun h130 => t1708 ctx m h0 h7 h15 h28 h43 h82 h130 h139 h185)
    (fun h131 => t1710 ctx m h0 h7 h15 h28 h43 h131 h139 h185)

theorem t1712 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h82 : W82 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h67 => Seeds.unit73 (r2309 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h67) h15 h43 h82)
    (fun h68 => Seeds.five3 (r1488 m) h0 h68 h185 (Seeds.swap_first h28))
    (fun h69 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t1713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL14 (r1280 m) (Seeds.swap_last h140) (Seeds.swap_last h156) (Seeds.swap_first h43) (Seeds.swap_first h31))
    (fun h32 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t1712 ctx m h0 h15 h28 h35 h43 h82 h140 h156 h185)

theorem t1714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h71 : W71 m) (h82 : W82 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.five32 (r540 m) (Seeds.swap_last h31) (Seeds.swap_first h71) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h140)) h120)
    (fun h121 => ctx.cL20 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL140 m h0 h7 h43 h123 h185)
    (fun h124 => ctx.cL203 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))

theorem t1715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h43 : W43 m) (h82 : W82 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h67 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h68 => Seeds.five3 (r1488 m) h0 h68 h185 (Seeds.swap_first h28))
    (fun h69 => Seeds.five6 (r732 m) h15 (Seeds.swap_first h0) h43 h159 h69)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => t1714 ctx m h0 h7 h28 h31 h43 h71 h82 h140 h159 h185)

theorem t1716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1715 ctx m h0 h7 h15 h28 h31 h43 h82 h140 h159 h185)
    (fun h32 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit74 (r4299 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h43)) h0)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL16 (r2666 m) (Seeds.swap_last h35) (Seeds.swap_last h159) (Seeds.swap_last h43) (Seeds.swap_last h15))

theorem t1717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h140 : W140 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL14 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1718 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t1713 ctx m h0 h7 h15 h28 h43 h82 h140 h156 h185)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t1716 ctx m h0 h7 h15 h28 h43 h82 h140 h159 h185)
    (fun h160 => t1717 ctx m h0 h7 h15 h28 h43 h82 h140 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t1719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h82 : W82 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t1711 ctx m h0 h7 h15 h28 h43 h82 h139 h185)
    (fun h140 => t1718 ctx m h0 h7 h15 h28 h43 h82 h140 h185)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.ct1702 m h0 h7 h15 h43 h80 h185)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t1719 ctx m h0 h7 h15 h28 h43 h82 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L37 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h43 : W43 m) (h185 : W185 m) : False :=
  t1720 ctx m h0 h7 h15 h28 h43 h185

theorem t1721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h65 : W65 m) (h70 : W70 m) (h100 : W100 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL66 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_first h127) (Seeds.swap_last h185) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h15)))

theorem t1722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t1721 ctx m h0 h7 h15 h65 h70 h100 h123 h127)
    (fun h101 => Seeds.five3 (r2670 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28) (Seeds.swap_last h15))

theorem t1723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1722 ctx m h0 h7 h15 h28 h32 h65 h70 h79 h123 h127)
    (fun h80 => ctx.cL247 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)) h80)
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL152 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h83) h123 h28)

theorem t1724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h70 : W70 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => t1723 ctx m h0 h7 h15 h28 h32 h65 h70 h123 h127)
    (fun h33 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL41 m h0 h7 h15 h28 h35 h123)

theorem t1725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h70 : W70 m) (h123 : W123 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1724 ctx m h0 h7 h15 h28 h65 h70 h123 h127)

theorem t1726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h70 : W70 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t1725 ctx m h0 h7 h15 h28 h70 h123 h127)
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL247 (r126 m) h7 h0 h70 h123 (Seeds.swap_last h131))

theorem L113 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h70 : W70 m) (h123 : W123 m) : False :=
  t1726 ctx m h0 h7 h15 h28 h70 h123

theorem t1727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h61 : W61 m) (h124 : W124 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.five34 (r2534 m) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h160) h66 (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h15))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => ctx.cL74 (r126 m) h7 h0 h68 h124 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.six6 (r1634 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h29)) h124 h129 (Seeds.swap_first h0) h34 h61)

theorem t1728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h33 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => t1727 ctx m h0 h7 h15 h29 h34 h61 h124 h129 h160)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => Seeds.unit100 (r3702 m) (Seeds.swap_last (Seeds.swap_first h15)) h61 (Seeds.swap_first h128) (Seeds.swap_first h160) h7)
    (fun h129 => t1728 ctx m h0 h7 h15 h29 h61 h124 h129 h160)
    (fun h130 => ctx.cL20 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t1730 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1039 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h183) h124)
    (fun h97 => Seeds.six49 (r1934 m) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h97) (Seeds.swap_first h140))
    (fun h98 => Seeds.unit72 (r702 m) (Seeds.swap_first h15) (Seeds.swap_first h160) (Seeds.swap_last h129) h98 h0)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.six64 (r2450 m) h183 (Seeds.swap_last h124) (Seeds.swap_last h160) (Seeds.swap_last h101) h29 (Seeds.swap_last (Seeds.swap_first h63)))

theorem t1731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six72 (r1728 m) (Seeds.swap_first h31) (Seeds.swap_last h63) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) h29 h183 h81)
    (fun h32 => Seeds.five40 (r2546 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h183) (Seeds.swap_last h32) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => t1730 ctx m h0 h7 h15 h29 h34 h63 h124 h129 h140 h160 h183)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cK55 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => t1731 ctx m h0 h7 h15 h29 h63 h81 h124 h129 h140 h160 h183)
    (fun h130 => ctx.cL20 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t1733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.six45 (r1236 m) h124 (Seeds.swap_first h160) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h0) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h7))
    (fun h183 => t1732 ctx m h0 h7 h15 h29 h63 h81 h124 h140 h160 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL219 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) h185 h0 (Seeds.swap_first h45))

theorem t1734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 (r722 m) (Seeds.swap_first h0) h15 (Seeds.swap_last (Seeds.swap_first h42)) h81)
    (fun h43 => ctx.cL11 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) (Seeds.swap_last h63) h15)
    (fun h44 => ctx.cL36 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160) (Seeds.swap_last h44))
    (fun h45 => t1733 ctx m h0 h7 h15 h29 h45 h63 h81 h124 h140 h160)
    (fun h46 => Seeds.five17 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h47 => Seeds.unit6 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_first h47))

theorem t1735 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h81 : W81 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h140 => t1734 ctx m h0 h7 h15 h29 h63 h81 h124 h140 h160)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1832 m) h124 (Seeds.swap_last h142) (Seeds.swap_last h160))
    (fun h143 => Seeds.unit66 (r481 m) h63 (Seeds.swap_first h160) (Seeds.swap_first h143) h81)

theorem t1736 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit61 (r677 m) h15 h32 (Seeds.swap_last h0) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h124 : W124 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.five37 (r1272 m) (Seeds.swap_last h139) (Seeds.swap_last h127) h7 (Seeds.swap_first h124) (Seeds.swap_last h96))
    (fun h128 => Seeds.unit100 (r1796 m) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h7) h160)
    (fun h129 => t1736 ctx m h0 h7 h15 h29 h63 h83 h96 h129 h160)
    (fun h130 => ctx.cL20 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t1738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t1737 ctx m h0 h7 h15 h29 h63 h83 h96 h124 h139 h160)
    (fun h140 => ctx.cL286 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h29))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1832 m) h124 (Seeds.swap_last h142) (Seeds.swap_last h160))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t1739 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r1233 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h68) (Seeds.swap_first h31))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h97 : W97 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit52 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h66))
    (fun h67 => L37 ctx (r126 m) h7 h0 (Seeds.swap_first h15) h63 h67 h160)
    (fun h68 => t1739 ctx m h0 h15 h29 h63 h68 h83 h160)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit74 (r715 m) (Seeds.swap_first h71) (Seeds.swap_first h63) (Seeds.swap_first h83) (Seeds.swap_first h124))

theorem t1741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t1738 ctx m h0 h7 h15 h29 h63 h83 h96 h124 h160 h182)
    (fun h97 => t1740 ctx m h0 h7 h15 h29 h63 h83 h97 h124 h160 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h63 : W63 m) (h83 : W83 m) (h97 : W97 m) (h124 : W124 m) (h127 : W127 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.five6 (r1694 m) (Seeds.swap_first h66) h63 (Seeds.swap_first h127) (Seeds.swap_first h139) h97)
    (fun h67 => L37 ctx (r126 m) h7 h0 (Seeds.swap_first h15) h63 h67 h160)
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL143 (r4038 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h71 => Seeds.unit74 (r715 m) (Seeds.swap_first h71) (Seeds.swap_first h63) (Seeds.swap_first h83) (Seeds.swap_first h124))

theorem t1743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h124 : W124 m) (h127 : W127 m) (h139 : W139 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1039 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h183) h124)
    (fun h97 => t1742 ctx m h0 h7 h15 h63 h83 h97 h124 h127 h139 h160)
    (fun h98 => Seeds.unit66 (r1999 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h160)) h127)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h124 : W124 m) (h127 : W127 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => t1743 ctx m h0 h7 h15 h29 h63 h83 h124 h127 h139 h160 h183)
    (fun h140 => Seeds.five2 (r4104 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r1832 m) h124 (Seeds.swap_last h142) (Seeds.swap_last h160))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t1745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h124 : W124 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => t1744 ctx m h0 h7 h15 h29 h63 h83 h124 h127 h160 h183)
    (fun h128 => Seeds.five13 (r1568 m) (Seeds.swap_first h15) h124 h128 (Seeds.swap_first h183) (Seeds.swap_first h160))
    (fun h129 => Seeds.six11 (r1716 m) h160 (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)) h129 (Seeds.swap_last h124) h183)
    (fun h130 => ctx.cL20 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t1746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h83 : W83 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t1741 ctx m h0 h7 h15 h29 h63 h83 h124 h160 h182)
    (fun h183 => t1745 ctx m h0 h7 h15 h29 h63 h83 h124 h160 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL243 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h80 => Seeds.unit107 (r2872 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last h0))
    (fun h81 => t1735 ctx m h0 h7 h15 h29 h63 h81 h124 h160)
    (fun h82 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => t1746 ctx m h0 h7 h15 h29 h63 h83 h124 h160)

theorem t1748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h124 : W124 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1729 ctx m h0 h7 h15 h29 h61 h124 h160)
    (fun h62 => ctx.cL5 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0) h15)
    (fun h63 => t1747 ctx m h0 h7 h15 h29 h63 h124 h160)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L270 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h124 : W124 m) (h160 : W160 m) : False :=
  t1748 ctx m h0 h7 h15 h29 h124 h160

theorem t1749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h83 : W83 m) (h98 : W98 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL17 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h127 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => Seeds.six86 (r2354 m) (Seeds.swap_last (Seeds.swap_first h130)) h43 (Seeds.swap_first h98) (Seeds.swap_first h83) h16 (Seeds.swap_last h138))
    (fun h131 => Seeds.unit66 (r249 m) h83 h131 (Seeds.swap_first h123) (Seeds.swap_first h64))

theorem t1750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h83 : W83 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t1749 ctx m h0 h7 h16 h25 h43 h64 h83 h98 h123 h138)
    (fun h99 => ctx.cL260 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_first h16) h0)
    (fun h100 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h83 : W83 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => Seeds.five0 (r1128 m) (Seeds.swap_last (Seeds.swap_first h0)) h16 (Seeds.swap_last (Seeds.swap_first h62)) h83)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => t1750 ctx m h0 h7 h16 h25 h43 h64 h83 h123 h138)
    (fun h65 => ctx.cL44 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h16))

theorem t1752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch23 m
    (fun h138 => t1751 ctx m h0 h7 h16 h25 h43 h83 h123 h138)
    (fun h139 => ctx.cK63 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t1753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h83 : W83 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)
    (fun h123 => t1752 ctx m h0 h7 h16 h25 h43 h83 h123)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h83 : W83 m) : False :=
  t1753 ctx m h0 h7 h16 h25 h43 h83

theorem t1754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => L37 ctx (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h130 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h67 : W67 m) (h130 : W130 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1754 ctx m h0 h7 h16 h26 h35 h45 h64 h130 h138 h183)

theorem t1756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r998 m) h121 (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => t1755 ctx m h0 h7 h16 h26 h45 h64 h67 h130 h138 h183)
    (fun h184 => ctx.cL243 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) (Seeds.swap_first h0) (Seeds.swap_first h26))
    (fun h185 => Seeds.unit73 (r1289 m) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h64)))

theorem t1757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => Seeds.six11 (r2930 m) (Seeds.swap_last h0) h66 h138 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h7))
    (fun h67 => t1756 ctx m h0 h7 h16 h26 h45 h64 h67 h121 h130 h138)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit83 (r3491 m) (Seeds.swap_first h138) h69 (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => ctx.cL24 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) h156 h138 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cK55 (r1976 m) (Seeds.swap_last h130) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h125) (Seeds.swap_first h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => L270 ctx (r1646 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h160) (Seeds.swap_first h26))
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1759 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h125 : W125 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => t1758 ctx m h0 h16 h26 h45 h125 h130 h138 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL243 (r1952 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h184) (Seeds.swap_first h0) (Seeds.swap_first h26))
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t1760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t1757 ctx m h0 h7 h16 h26 h45 h64 h121 h130 h138)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1759 ctx m h0 h7 h16 h26 h45 h64 h125 h130 h138)

theorem t1761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.six49 (r752 m) (Seeds.swap_last h185) h66 h16 (Seeds.swap_last h121) h99 h7)
    (fun h67 => Seeds.unit6 (r2528 m) h99 (Seeds.swap_first h67) (Seeds.swap_first h79))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL16 (r2960 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h99) h69 (Seeds.swap_first h16))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h99 : W99 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t1761 ctx m h0 h7 h16 h79 h99 h121 h130 h185)

theorem t1763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => t1762 ctx m h0 h7 h16 h26 h64 h79 h99 h121 h130)
    (fun h100 => Seeds.six17 (r2580 m) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h158))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1764 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five32 (r170 m) h79 h64 h31 h130 (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => Seeds.five37 (r746 m) h33 h45 h130 h160 h64)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t1765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t1763 ctx m h0 h7 h16 h26 h45 h64 h79 h121 h130 h141 h158)
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => t1764 ctx m h0 h16 h26 h45 h64 h79 h130 h160)
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.six64 (r1488 m) h64 h79 h180 (Seeds.swap_last (Seeds.swap_first h125)) h141 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t1767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => t1765 ctx m h0 h7 h16 h26 h45 h64 h79 h121 h130 h141)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1766 ctx m h0 h7 h16 h26 h64 h79 h125 h130 h141)

theorem t1768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => ctx.cL140 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h80) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => Seeds.unit6 (r1010 m) h156 h45 h99)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL165 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h31) h120 h64)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1768 ctx m h0 h26 h35 h45 h64 h80 h130 h156)

theorem t1770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => t1769 ctx m h0 h16 h26 h45 h64 h80 h120 h130 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))

theorem t1771 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.six31 (r2690 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h160) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => Seeds.unit66 (r493 m) (Seeds.swap_first h64) (Seeds.swap_first h130) (Seeds.swap_first h160) (Seeds.swap_first h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t1770 ctx m h0 h7 h16 h26 h45 h64 h80 h130 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.six17 (r168 m) h0 h130 h80 (Seeds.swap_first h45) (Seeds.swap_last h158) h141 h16)
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => t1771 ctx m h0 h16 h26 h45 h64 h80 h130 h160)
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1767 ctx m h0 h7 h16 h26 h45 h64 h79 h130 h141)
    (fun h80 => t1772 ctx m h0 h7 h16 h26 h45 h64 h80 h130 h141)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit72 (r3500 m) (Seeds.swap_last (Seeds.swap_first h82)) h0 (Seeds.swap_first h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h83 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h143) (Seeds.swap_last h96) (Seeds.swap_first h0))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => Seeds.five2 (r3774 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h120 : W120 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL165 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h31) h120 h64)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => ctx.cL24 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h33) (Seeds.swap_last h45) h120)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1774 ctx m h0 h16 h26 h35 h45 h64 h130 h143)

theorem t1776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h143) (Seeds.swap_last h96) (Seeds.swap_first h0))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h67 : W67 m) (h130 : W130 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => Seeds.unit80 (r1029 m) h143 (Seeds.swap_first h7) (Seeds.swap_first h180) (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1776 ctx m h0 h7 h16 h26 h35 h45 h64 h130 h143 h180)

theorem t1778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit80 (r1460 m) h121 (Seeds.swap_last h143) h26 h180 (Seeds.swap_last h16) (Seeds.swap_first h66))
    (fun h67 => t1777 ctx m h0 h7 h16 h26 h45 h64 h67 h130 h143 h180)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1779 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h100 : W100 m) (h130 : W130 m) (h143 : W143 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit111 (r2104 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h7)) h183 (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => Seeds.six73 (r2720 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h183) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t1780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h143 : W143 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_first h143) (Seeds.swap_last h96) (Seeds.swap_first h0))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r3008 m) (Seeds.swap_first h45) (Seeds.swap_last h98) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => t1779 ctx m h0 h7 h16 h26 h45 h64 h100 h130 h143 h183)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h121 : W121 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t1778 ctx m h0 h7 h16 h26 h45 h64 h121 h130 h143 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => t1780 ctx m h0 h7 h16 h26 h45 h64 h130 h143 h183)
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => t1775 ctx m h0 h16 h26 h45 h64 h120 h130 h143)
    (fun h121 => t1781 ctx m h0 h7 h16 h26 h45 h64 h121 h130 h143)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL20 (r3872 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h125))

theorem t1783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => t1760 ctx m h0 h7 h16 h26 h45 h64 h130 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1773 ctx m h0 h7 h16 h26 h45 h64 h130 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => t1782 ctx m h0 h7 h16 h26 h45 h64 h130 h143)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L37 ctx, L113 ctx, L270 ctx, L304 ctx, t1783 ctx⟩

end SevenDirections.Checked.B21
