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

/-! Conditional deductions for the seven-point chord proof, block 47. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B46

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL248 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W69 m → W123 m → False
  cL71 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W130 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL310 : ∀ m : Model G, W0 m → W7 m → W26 m → W129 m → W142 m → W156 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL185 : ∀ m : Model G, W0 m → W7 m → W28 m → W66 m → W123 m → W184 m → False
  cL218 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W82 m → W98 m → False
  cL201 : ∀ m : Model G, W0 m → W7 m → W28 m → W80 m → W123 m → W161 m → False
  cL205 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W123 m → W161 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL112 : ∀ m : Model G, W0 m → W7 m → W44 m → W68 m → W129 m → W139 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL59 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W71 m → W141 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  cL85 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W67 m → W130 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL57 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W46 m → W69 m → W98 m → False
  cL76 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W69 m → W121 m → False
  cL84 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W34 m → W67 m → W130 m → False
  ct3735 : ∀ m : Model G, W0 m → W14 m → W29 m → W33 m → W43 m → W70 m → W81 m → W98 m → W129 m → W184 m → False
  ct3736 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W81 m → W98 m → W138 m → W160 m → W185 m → False

theorem t3659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL247 (r252 m) h31 (Seeds.swap_last h0) h65 (Seeds.swap_first h129) (Seeds.swap_last h124))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL189 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h129) h138 h65)
    (fun h35 => ctx.cL294 (r1010 m) (Seeds.swap_last h27) h157 (Seeds.swap_last h35) (Seeds.swap_first h129) h138 h14)

theorem t3660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL214 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h27)) h182 (Seeds.swap_last h0) (Seeds.swap_last h14))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL24 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h100) (Seeds.swap_first h129))
    (fun h101 => ctx.cL69 (r1140 m) h157 (Seeds.swap_last h27) h7 (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h65))

theorem t3661 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t3660 ctx m h0 h7 h14 h27 h65 h124 h129 h140 h157 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r602 m) h27 h140 h184)
    (fun h185 => ctx.cL107 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 (Seeds.swap_first h129) (Seeds.swap_last h185))

theorem t3662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => t3659 ctx m h0 h14 h27 h65 h124 h129 h138 h157)
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => t3661 ctx m h0 h7 h14 h27 h65 h124 h129 h140 h157)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t3662 ctx m h0 h7 h14 h27 h65 h124 h129 h157)
    (fun h158 => ctx.cL281 m h0 h7 h14 h27 h65 h158)
    (fun h159 => Seeds.unit6 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL20 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem L99 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h129 : W129 m) : False :=
  t3663 ctx m h0 h7 h14 h27 h65 h124 h129

theorem t3664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.five36 (r558 m) (Seeds.swap_last h43) (Seeds.swap_last h67) (Seeds.swap_first h28) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL216 (r1014 m) (Seeds.swap_last h121) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_first h180) (Seeds.swap_first h67))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL71 m h0 h7 h14 h28 h123 h130)
    (fun h124 => Seeds.five0 (r3362 m) (Seeds.swap_first h28) (Seeds.swap_first h124) (Seeds.swap_first h34) (Seeds.swap_first h130))
    (fun h125 => ctx.cL231 m h0 h7 h14 h28 h34 h125)

theorem t3665 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t3664 ctx m h0 h7 h14 h28 h34 h43 h67 h130 h180)
    (fun h181 => Seeds.unit59 (r837 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h28 h14)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t3666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => ctx.cL29 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_last h43) (Seeds.swap_last h156) h0 h28)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => t3665 ctx m h0 h7 h14 h28 h34 h43 h67 h130 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t3667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => t3666 ctx m h0 h7 h14 h28 h34 h43 h67 h130)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem L85 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h67 : W67 m) (h130 : W130 m) : False :=
  t3667 ctx m h0 h7 h14 h28 h34 h67 h130

theorem t3668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h82 => ctx.cL278 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3669 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h98 : W98 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.six49 (r1596 m) (Seeds.swap_first h98) (Seeds.swap_last h28) (Seeds.swap_first h7) (Seeds.swap_last h180) (Seeds.swap_last h35) h139)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL3 (r920 m) (Seeds.swap_last h126) h139 (Seeds.swap_first h7) h183)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => t3668 ctx m h0 h7 h14 h28 h35 h61 h98 h124 h126 h139 h185)

theorem t3670 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h61 : W61 m) (h98 : W98 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h124 => t3669 ctx m h0 h7 h14 h28 h35 h61 h98 h124 h126 h139)
    (fun h125 => ctx.cL312 (r126 m) h7 h0 h61 h35 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t3671 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => ctx.cL59 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_first h81) (Seeds.swap_first h70) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h43 => Seeds.five13 (r2318 m) (Seeds.swap_first h121) (Seeds.swap_last h35) (Seeds.swap_last h28) (Seeds.swap_first h98) (Seeds.swap_first h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL73 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h0 h70 h46 (Seeds.swap_first h35))
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t3672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t3671 ctx m h0 h7 h14 h28 h35 h63 h70 h81 h98 h121 h139)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h124 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h125 => ctx.cL107 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h126) (Seeds.swap_last h14))

theorem t3673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h98 : W98 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3672 ctx m h0 h7 h14 h28 h35 h63 h70 h81 h98 h126 h139)
    (fun h82 => ctx.cL24 (r126 m) h7 h0 h63 h82 (Seeds.swap_first h126))
    (fun h83 => Seeds.five21 (r866 m) h126 (Seeds.swap_last h35) (Seeds.swap_last h28) h63 (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h98 : W98 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL243 (r2198 m) (Seeds.swap_first h67) (Seeds.swap_first h63) h98 (Seeds.swap_first h126) (Seeds.swap_first h139))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t3673 ctx m h0 h7 h14 h28 h35 h63 h70 h98 h126 h139)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3670 ctx m h0 h7 h14 h28 h35 h61 h98 h126 h139)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t3674 ctx m h0 h7 h14 h28 h35 h63 h98 h126 h139)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))

theorem t3676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL143 (r1086 m) h28 h7 (Seeds.swap_last h140) (Seeds.swap_last h98) (Seeds.swap_first h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.five35 (r3846 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h184) (Seeds.swap_last h42) (Seeds.swap_last h159) h28)
    (fun h185 => Seeds.six70 (r3758 m) (Seeds.swap_first h14) (Seeds.swap_first h140) (Seeds.swap_first h0) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h185))

theorem t3677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL29 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) h28 (Seeds.swap_first h140) (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1130 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h159 => t3676 ctx m h0 h7 h14 h28 h42 h98 h126 h140 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.six52 (r4160 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h140)))

theorem t3678 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h61 : W61 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL143 (r1086 m) h28 h7 (Seeds.swap_last h140) (Seeds.swap_last h98) (Seeds.swap_first h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.six35 (r1166 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h43) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h140) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h35)))
    (fun h184 => Seeds.unit6 (r1040 m) (Seeds.swap_last h156) h140 h184)
    (fun h185 => Seeds.unit107 (r711 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h156)) h61 (Seeds.swap_last h14) (Seeds.swap_first h28))

theorem t3679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3678 ctx m h0 h7 h14 h28 h35 h43 h61 h98 h126 h140 h156)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit59 (r1301 m) (Seeds.swap_first h63) (Seeds.swap_last h140) h7 (Seeds.swap_last h156) (Seeds.swap_first h14))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.six35 (r966 m) (Seeds.swap_last h140) (Seeds.swap_last h35) h65 h98 (Seeds.swap_last (Seeds.swap_first h0)) h14 h43)

theorem t3680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL68 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) h140 h43 (Seeds.swap_first h35))
    (fun h82 => ctx.cL218 m h0 h7 h28 h67 h82 h98)
    (fun h83 => Seeds.six64 (r320 m) h98 h35 (Seeds.swap_last h43) (Seeds.swap_first h83) (Seeds.swap_last h14) (Seeds.swap_last h67))

theorem t3681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t3680 ctx m h0 h7 h14 h28 h35 h43 h67 h98 h140)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL278 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h28))
    (fun h70 => ctx.cL276 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h43) (Seeds.swap_last h28))
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t3682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => t3679 ctx m h0 h7 h14 h28 h35 h43 h98 h126 h140 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL20 (r1130 m) (Seeds.swap_last h28) (Seeds.swap_last h158) (Seeds.swap_last h98))
    (fun h159 => Seeds.unit52 (r434 m) (Seeds.swap_last h43) (Seeds.swap_last h98) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t3681 ctx m h0 h7 h14 h28 h35 h43 h98 h126 h140 h161)

theorem t3683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => t3677 ctx m h0 h7 h14 h28 h35 h42 h98 h126 h140)
    (fun h43 => t3682 ctx m h0 h7 h14 h28 h35 h43 h98 h126 h140)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t3684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t3675 ctx m h0 h7 h14 h28 h35 h98 h126 h139)
    (fun h140 => t3683 ctx m h0 h7 h14 h28 h35 h98 h126 h140)
    (fun h141 => ctx.cL62 (r3660 m) (Seeds.swap_first h98) (Seeds.swap_first h35) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h28) (Seeds.swap_last h0))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L46 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h126 : W126 m) : False :=
  t3684 ctx m h0 h7 h14 h28 h35 h98 h126

theorem t3685 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.six19 (r60 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h127) h14 (Seeds.swap_last h98) h28 h69)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL20 (r926 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.five21 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h185) h127 h14)

theorem t3686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h98 : W98 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL24 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h138) (Seeds.swap_last h156) (Seeds.swap_first h0))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL15 (r3278 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h31))
    (fun h160 => ctx.cL68 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_first h46) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h138))
    (fun h161 => ctx.cL29 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h183)) h28 (Seeds.swap_first h124))

theorem t3687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit59 (r837 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h28 h14)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => t3686 ctx m h0 h14 h28 h31 h46 h98 h124 h130 h138 h183)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))

theorem t3688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h130 : W130 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL248 m h0 h7 h14 h28 h69 h123)
    (fun h124 => t3687 ctx m h0 h7 h14 h28 h31 h46 h61 h69 h98 h124 h130 h138)
    (fun h125 => Seeds.six28 (r128 m) (Seeds.swap_last (Seeds.swap_first h125)) h31 h28 h130 h7 h46)

theorem t3689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t3685 ctx m h7 h14 h28 h61 h69 h98 h127 h138)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t3688 ctx m h0 h7 h14 h28 h31 h46 h61 h69 h98 h130 h138)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3690 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h81 : W81 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch21 m
    (fun h126 => ctx.cL205 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h98 (Seeds.swap_first h126) h81 (Seeds.swap_first h46))
    (fun h127 => ctx.cL201 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) h98 (Seeds.swap_first h127) h81 (Seeds.swap_first h46))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cL246 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) h139 (Seeds.swap_last h81) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3691 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h83 : W83 m) (h98 : W98 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit72 (r3596 m) (Seeds.swap_first h156) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h31)) h83 (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.six52 (r2582 m) (Seeds.swap_last h83) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h14)) h183 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h160))
    (fun h161 => Seeds.six72 (r3794 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h98)) h28 (Seeds.swap_last h139) (Seeds.swap_first h83))

theorem t3692 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => L99 ctx (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h69) (Seeds.swap_last h61) (Seeds.swap_last h7))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => t3691 ctx m h0 h14 h28 h31 h46 h61 h83 h98 h139 h183)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3693 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3690 ctx m h0 h14 h46 h61 h69 h81 h98 h139)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3692 ctx m h0 h7 h14 h28 h31 h46 h61 h69 h83 h98 h139)

theorem t3694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) : False :=
  branch23 m
    (fun h138 => t3689 ctx m h0 h7 h14 h28 h31 h46 h61 h69 h98 h138)
    (fun h139 => t3693 ctx m h0 h7 h14 h28 h31 h46 h61 h69 h98 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL165 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h0) (Seeds.swap_last h61))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h124 : W124 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL189 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h35))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL42 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 h35 h81)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h124 : W124 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL47 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h35) (Seeds.swap_last h181) h7)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => t3695 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h98 h124 h159 h185)

theorem t3697 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL47 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h35) (Seeds.swap_last h181) h7)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL29 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h183)) h28 (Seeds.swap_first h124))
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL24 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h138) (Seeds.swap_last h156) (Seeds.swap_first h0))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t3696 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h98 h124 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => t3697 ctx m h7 h14 h28 h35 h46 h61 h69 h98 h124 h138 h161)

theorem t3699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL248 m h0 h7 h14 h28 h69 h123)
    (fun h124 => t3698 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h98 h124 h138)
    (fun h125 => ctx.cL312 (r126 m) h7 h0 h61 h35 (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t3700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h98 : W98 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => ctx.cL312 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) h183 (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.six72 (r3794 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h98)) h28 (Seeds.swap_last h139) (Seeds.swap_first h83))

theorem t3701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL47 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h35) (Seeds.swap_last h181) h7)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => t3700 ctx m h0 h28 h35 h46 h61 h69 h83 h98 h139 h183)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL42 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_last h0) h98 h35 h81)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3701 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h83 h98 h139)

theorem t3703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) : False :=
  branch23 m
    (fun h138 => t3699 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h98 h138)
    (fun h139 => t3702 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h98 h139)
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => ctx.cL165 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h0) (Seeds.swap_last h61))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3704 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3694 ctx m h0 h7 h14 h28 h31 h46 h61 h69 h98)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL17 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h46 (Seeds.swap_first h69))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => t3703 ctx m h0 h7 h14 h28 h35 h46 h61 h69 h98)

theorem t3705 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => ctx.cL80 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last h0) (Seeds.swap_first h120) h98 (Seeds.swap_first h46))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL248 m h0 h7 h14 h28 h69 h123)
    (fun h124 => ctx.cL73 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h138) (Seeds.swap_first h79) (Seeds.swap_first h0) (Seeds.swap_last h14))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t3705 ctx m h0 h7 h14 h28 h46 h65 h69 h79 h98 h127 h138)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit92 (r1383 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h65) (Seeds.swap_first h14) h130 (Seeds.swap_last h28))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3707 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => ctx.cL229 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h69) (Seeds.swap_first h185) h7)

theorem t3708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) : False :=
  branch23 m
    (fun h138 => t3706 ctx m h0 h7 h14 h28 h46 h65 h69 h79 h98 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => t3707 ctx m h0 h7 h14 h28 h46 h65 h69 h98 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3708 ctx m h0 h7 h14 h28 h46 h65 h69 h79 h98)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h69 : W69 m) (h98 : W98 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3704 ctx m h0 h7 h14 h28 h46 h61 h69 h98)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t3709 ctx m h0 h7 h14 h28 h46 h65 h69 h98)

theorem L57 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h46 : W46 m) (h69 : W69 m) (h98 : W98 m) : False :=
  t3710 ctx m h0 h7 h14 h28 h46 h69 h98

theorem t3711 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h69 : W69 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => ctx.cL185 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h121 (Seeds.swap_first h69) h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL78 (r1752 m) (Seeds.swap_last h69) (Seeds.swap_last h130) h183 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h184 => ctx.cL112 (r2474 m) (Seeds.swap_last (Seeds.swap_first h69)) h184 (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h141))
    (fun h185 => ctx.cL192 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h14 (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h185)))

theorem t3712 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h69 : W69 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h139 => L99 ctx (r126 m) h7 h0 (Seeds.swap_last h14) h64 (Seeds.swap_first h29) h121 h139)
    (fun h140 => ctx.cL78 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h14 h140 (Seeds.swap_first h69))
    (fun h141 => t3711 ctx m h0 h7 h14 h29 h33 h69 h121 h130 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3713 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h69 : W69 m) (h121 : W121 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL115 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69) (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => t3712 ctx m h0 h7 h14 h29 h33 h64 h69 h121 h130)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h69 : W69 m) (h121 : W121 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r866 m) h126 h33 h69)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t3713 ctx m h0 h7 h14 h29 h33 h69 h121 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L76 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h69 : W69 m) (h121 : W121 m) : False :=
  t3714 ctx m h0 h7 h14 h29 h33 h69 h121

theorem t3715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h122 : W122 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h157 => Seeds.five21 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last h130) h0)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL140 (r168 m) (Seeds.swap_last h7) h62 h67 (Seeds.swap_first h122) (Seeds.swap_last h160))
    (fun h161 => Seeds.six87 (r198 m) h122 h62 h81 h7 (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h43) h98 (Seeds.swap_last h14))

theorem t3716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit83 (r1348 m) h43 h67 (Seeds.swap_first h0) h120 (Seeds.swap_first h7) (Seeds.swap_last h29))
    (fun h121 => ctx.cL52 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h98 (Seeds.swap_first h7) (Seeds.swap_first h81))
    (fun h122 => t3715 ctx m h0 h7 h14 h29 h34 h43 h62 h67 h81 h98 h122 h130)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t3716 ctx m h0 h7 h14 h29 h34 h43 h62 h67 h81 h98 h130)
    (fun h63 => Seeds.six6 (r992 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h43))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3718 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3717 ctx m h0 h7 h14 h29 h34 h43 h67 h81 h98 h130)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.six35 (r1806 m) (Seeds.swap_last h130) (Seeds.swap_last h83) (Seeds.swap_first h29) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14) h67)

theorem t3719 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h100 : W100 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h34))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.five13 (r120 m) h7 h67 h81 h100 h185)

theorem t3720 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h100 : W100 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit98 (r1762 m) h181 h62 (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last h43) (Seeds.swap_last h29))
    (fun h63 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h83 : W83 m) (h100 : W100 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.five36 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h34))
    (fun h181 => t3720 ctx m h0 h7 h29 h34 h43 h67 h100 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r1325 m) h43 h67 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h100 : W100 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3719 ctx m h0 h7 h34 h43 h67 h81 h100 h130)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3721 ctx m h0 h7 h29 h34 h43 h67 h83 h100 h130)

theorem t3723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t3718 ctx m h0 h7 h14 h29 h34 h43 h67 h98 h130)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t3722 ctx m h0 h7 h14 h29 h34 h43 h67 h100 h130)
    (fun h101 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem t3724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h83 : W83 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL296 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h156) h14)
    (fun h98 => Seeds.six35 (r1806 m) (Seeds.swap_last h130) (Seeds.swap_last h83) (Seeds.swap_first h29) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14) h67)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL288 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_last h34) (Seeds.swap_first h45))
    (fun h101 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem t3725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit72 (r2154 m) (Seeds.swap_first h79) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h45)) h130 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL71 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_first h29))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3724 ctx m h0 h7 h14 h29 h34 h45 h63 h67 h83 h130 h156)

theorem t3726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.five35 (r182 m) h62 (Seeds.swap_last h14) (Seeds.swap_first h29) (Seeds.swap_first h34) (Seeds.swap_first h156))
    (fun h63 => t3725 ctx m h0 h7 h14 h29 h34 h45 h63 h67 h130 h156)
    (fun h64 => ctx.cL147 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) (Seeds.swap_last h45) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3727 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit72 (r2154 m) (Seeds.swap_first h79) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h45)) h130 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL71 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 (Seeds.swap_last h14) (Seeds.swap_first h45) (Seeds.swap_first h29))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r320 m) (Seeds.swap_last h67) h97 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL237 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => t3727 ctx m h0 h7 h14 h29 h34 h45 h63 h130 h185)

theorem t3729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h97 : W97 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t3728 ctx m h0 h7 h14 h29 h34 h45 h63 h67 h97 h130 h160)
    (fun h64 => ctx.cL184 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h34 h160)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3730 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h45 : W45 m) (h81 : W81 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cK63 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit72 (r2154 m) (Seeds.swap_first h79) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h45)) h130 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3730 ctx m h0 h7 h14 h45 h81 h98 h130)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.six35 (r1806 m) (Seeds.swap_last h130) (Seeds.swap_last h83) (Seeds.swap_first h29) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h14) h67)

theorem t3732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t3729 ctx m h0 h7 h14 h29 h34 h45 h67 h97 h130 h160)
    (fun h98 => t3731 ctx m h0 h7 h14 h29 h34 h45 h67 h98 h130)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))

theorem t3733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h45 : W45 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => t3726 ctx m h0 h7 h14 h29 h34 h45 h67 h130 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3732 ctx m h0 h7 h14 h29 h34 h45 h67 h130 h160)
    (fun h161 => ctx.cL310 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) h161 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h14) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t3734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h43 => t3723 ctx m h0 h7 h14 h29 h34 h43 h67 h130)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t3733 ctx m h0 h7 h14 h29 h34 h45 h67 h130)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))

theorem L84 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h67 : W67 m) (h130 : W130 m) : False :=
  t3734 ctx m h0 h7 h14 h29 h34 h67 h130

theorem t3735 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h129 : W129 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit111 (r2064 m) h129 h184 h157 h81 (Seeds.swap_first h0) h98)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.six24 (r1758 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h161)) h184 (Seeds.swap_last h43) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h70))

theorem t3736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h81 : W81 m) (h98 : W98 m) (h138 : W138 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL52 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h98 (Seeds.swap_first h7) (Seeds.swap_first h81))
    (fun h122 => ctx.cL219 m h0 h7 h14 h33 h81 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL52 (r1832 m) h124 (Seeds.swap_first h138) h185 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h160) (Seeds.swap_last h33))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L99 ctx, L85 ctx, L46 ctx, L57 ctx, L76 ctx, L84 ctx, t3735 ctx, t3736 ctx⟩

end SevenDirections.Checked.B46
