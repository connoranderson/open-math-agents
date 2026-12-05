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
import FourLabels38
import FourLabels39
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 11. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B10

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  ct812 : ∀ m : Model G, W7 m → W15 m → W43 m → W80 m → W123 m → W185 m → False
  ct813 : ∀ m : Model G, W0 m → W7 m → W17 m → W25 m → W43 m → W64 m → W80 m → W99 m → W123 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  ct896 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W45 m → W96 m → W120 m → W127 m → W142 m → W159 m → W184 m → False

theorem t814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.ct812 m h7 h15 h43 h80 h123 h185)
    (fun h16 => Seeds.unit100 (r3099 m) (Seeds.swap_last h25) h16 (Seeds.swap_first h99) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h17 => ctx.ct813 m h0 h7 h17 h25 h43 h64 h80 h99 h123 h185)

theorem t815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h80 : W80 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r566 m) (Seeds.swap_last h80) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t814 ctx m h0 h7 h25 h43 h64 h80 h99 h123 h185)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t816 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit73 (r1589 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h185) (Seeds.swap_first h66) h33 h43 h100)
    (fun h139 => Seeds.five32 (r24 m) h25 h33 h80 h139 (Seeds.swap_last h185))
    (fun h140 => ctx.cL15 (r170 m) (Seeds.swap_last h7) h80 h140 (Seeds.swap_last h123))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t817 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h131 : W131 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t816 ctx m h7 h25 h33 h43 h66 h80 h100 h123 h185)
    (fun h67 => Seeds.six35 (r1524 m) (Seeds.swap_last h123) h67 (Seeds.swap_last h43) (Seeds.swap_first h100) h17 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h185))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL20 (r1920 m) h17 (Seeds.swap_last h69) (Seeds.swap_last h33))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL66 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => t817 ctx m h7 h17 h25 h33 h43 h80 h100 h123 h131 h185)

theorem t819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.six11 (r1446 m) h43 h32 h185 (Seeds.swap_first h7) h17 h80)
    (fun h33 => t818 ctx m h0 h7 h17 h25 h33 h43 h80 h100 h123 h185)
    (fun h34 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t820 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.six11 (r1446 m) h43 h32 h185 (Seeds.swap_first h7) h17 h80)
    (fun h33 => Seeds.five32 (r24 m) h25 h33 h80 h139 (Seeds.swap_last h185))
    (fun h34 => Seeds.unit83 (r2060 m) (Seeds.swap_first h185) (Seeds.swap_first h34) h17 (Seeds.swap_first h7) h80 h139)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.six53 (r24 m) h25 h65 h17 h43 (Seeds.swap_last h0) h80 h138)
    (fun h139 => t820 ctx m h0 h7 h17 h25 h43 h80 h100 h123 h139 h185)
    (fun h140 => ctx.cL15 (r170 m) (Seeds.swap_last h7) h80 h140 (Seeds.swap_last h123))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r566 m) (Seeds.swap_last h80) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t819 ctx m h0 h7 h17 h25 h43 h64 h80 h100 h123 h185)
    (fun h65 => t821 ctx m h0 h7 h17 h25 h43 h65 h80 h100 h123 h185)

theorem t823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.ct812 m h7 h15 h43 h80 h123 h185)
    (fun h16 => Seeds.unit66 (r1737 m) (Seeds.swap_last h16) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h0))
    (fun h17 => t822 ctx m h0 h7 h17 h25 h43 h80 h100 h123 h185)

theorem t824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h80 : W80 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t815 ctx m h0 h7 h25 h43 h80 h99 h123 h185)
    (fun h100 => t823 ctx m h0 h7 h25 h43 h80 h100 h123 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h62 : W62 m) (h81 : W81 m) (h123 : W123 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h62 : W62 m) (h81 : W81 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t825 ctx m h0 h7 h43 h62 h81 h123 h138 h185)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => Seeds.five3 (r2558 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit61 (r635 m) (Seeds.swap_first h33) h98 (Seeds.swap_last h25) (Seeds.swap_first h157) (Seeds.swap_first h185))
    (fun h158 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit66 (r1107 m) h32 h185 (Seeds.swap_last (Seeds.swap_first h65)) h25)
    (fun h33 => t827 ctx m h0 h7 h25 h33 h43 h81 h98 h123 h185)
    (fun h34 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h35 => Seeds.six11 (r2166 m) h43 h14 (Seeds.swap_last h185) (Seeds.swap_first h25) h35 h98)

theorem t829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL66 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.five5 (r240 m) (Seeds.swap_last h0) h25 h65 (Seeds.swap_last h128) (Seeds.swap_last h185))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit59 (r462 m) (Seeds.swap_last h131) h43 h17 (Seeds.swap_last h25) (Seeds.swap_first h81))

theorem t830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit66 (r1107 m) h32 h185 (Seeds.swap_last (Seeds.swap_first h65)) h25)
    (fun h33 => t829 ctx m h0 h17 h25 h33 h43 h65 h81 h123 h185)
    (fun h34 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h35 => Seeds.five0 (r1728 m) (Seeds.swap_last (Seeds.swap_first h7)) h17 (Seeds.swap_last (Seeds.swap_first h25)) h35)

theorem t831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t828 ctx m h0 h7 h14 h25 h43 h65 h81 h98 h123 h185)
    (fun h15 => ctx.cL20 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h15)
    (fun h16 => Seeds.five40 (r276 m) (Seeds.swap_last h0) h65 h25 (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h17 => t830 ctx m h0 h7 h17 h25 h43 h65 h81 h123 h185)

theorem t832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.five21 (r2534 m) h65 h66 (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h138))
    (fun h139 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)
    (fun h140 => Seeds.six31 (r1448 m) h43 h0 (Seeds.swap_last (Seeds.swap_first h66)) h140 h25 (Seeds.swap_first h100) h81)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t832 ctx m h0 h7 h25 h33 h43 h65 h66 h81 h100 h185)
    (fun h67 => Seeds.five13 (r120 m) h7 h67 h81 h100 h185)
    (fun h68 => Seeds.unit74 (r2137 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h68) h25)
    (fun h69 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => Seeds.six39 (r1038 m) (Seeds.swap_last h65) h43 (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h25))
    (fun h71 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit66 (r1107 m) h32 h185 (Seeds.swap_last (Seeds.swap_first h65)) h25)
    (fun h33 => t833 ctx m h0 h7 h25 h33 h43 h65 h81 h100 h185)
    (fun h34 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t831 ctx m h0 h7 h25 h43 h65 h81 h98 h123 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t834 ctx m h0 h7 h25 h43 h65 h81 h100 h123 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h81 : W81 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => t826 ctx m h0 h7 h43 h62 h81 h123 h185)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t835 ctx m h0 h7 h25 h43 h65 h81 h123 h185)

theorem t837 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five37 (r2532 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h35 => Seeds.six53 m h7 h64 h35 h43 h0 h98 h156)

theorem t838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t837 ctx m h0 h7 h25 h43 h64 h82 h98 h123 h156)
    (fun h157 => Seeds.unit66 (r415 m) (Seeds.swap_first h15) (Seeds.swap_first h157) (Seeds.swap_last h185) h82)
    (fun h158 => ctx.cL20 (r290 m) (Seeds.swap_last h25) h98 h158)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit83 (r4256 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h43))
    (fun h158 => ctx.cL20 (r290 m) (Seeds.swap_last h25) h98 h158)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t840 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h139 : W139 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit72 (r1395 m) h25 (Seeds.swap_last h185) (Seeds.swap_last h98) (Seeds.swap_last h139) h33)
    (fun h34 => Seeds.five37 (r2532 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h35 => Seeds.six53 m h7 h64 h35 h43 h0 h98 h156)

theorem t841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t840 ctx m h0 h7 h25 h43 h64 h82 h98 h123 h139 h156 h185)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => ctx.cL20 (r290 m) (Seeds.swap_last h25) h98 h158)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t839 ctx m h0 h7 h16 h25 h43 h82 h98 h123 h138 h185)
    (fun h139 => t841 ctx m h0 h7 h25 h43 h64 h82 h98 h123 h139 h185)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.five37 (r2318 m) (Seeds.swap_first h123) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h64) (Seeds.swap_first h14))
    (fun h15 => t838 ctx m h0 h7 h15 h25 h43 h64 h82 h98 h123 h185)
    (fun h16 => t842 ctx m h0 h7 h16 h25 h43 h64 h82 h98 h123 h185)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t844 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h25 : W25 m) (h33 : W33 m) (h43 : W43 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit61 (r635 m) (Seeds.swap_first h33) h98 (Seeds.swap_last h25) (Seeds.swap_first h157) (Seeds.swap_first h185))
    (fun h158 => ctx.cL20 (r290 m) (Seeds.swap_last h25) h98 h158)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h25 : W25 m) (h43 : W43 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => t844 ctx m h7 h25 h33 h43 h98 h123 h185)
    (fun h34 => Seeds.five37 (r2532 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h35 => Seeds.six11 (r2166 m) h43 h14 (Seeds.swap_last h185) (Seeds.swap_first h25) h35 h98)

theorem t846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h67 => Seeds.unit73 (r2309 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h67) h15 h43 h82)
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit60 (r3509 m) h156 h15 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t846 ctx m h0 h15 h43 h65 h82 h98 h140 h156 h185)
    (fun h157 => Seeds.unit66 (r415 m) (Seeds.swap_first h15) (Seeds.swap_first h157) (Seeds.swap_last h185) h82)
    (fun h158 => ctx.cL20 (r290 m) (Seeds.swap_last h25) h98 h158)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit72 (r697 m) h15 (Seeds.swap_first h185) (Seeds.swap_last h139) (Seeds.swap_last h98) h7)
    (fun h140 => t847 ctx m h0 h7 h15 h25 h43 h65 h82 h98 h123 h140 h185)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t845 ctx m h0 h7 h14 h25 h43 h82 h98 h123 h185)
    (fun h15 => t848 ctx m h0 h7 h15 h25 h43 h65 h82 h98 h123 h185)
    (fun h16 => Seeds.five40 (r276 m) (Seeds.swap_last h0) h65 h25 (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r560 m) (Seeds.swap_last h98) h62 (Seeds.swap_first h185))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t843 ctx m h0 h7 h25 h43 h64 h82 h98 h123 h185)
    (fun h65 => t849 ctx m h0 h7 h25 h43 h65 h82 h98 h123 h185)

theorem t851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h82 : W82 m) (h99 : W99 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.five13 (r240 m) h25 h66 h99 h82 (Seeds.swap_last h185))
    (fun h67 => ctx.cL20 (r278 m) h67 (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h68 => ctx.cL66 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h99) h0 (Seeds.swap_last h7))
    (fun h69 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r4010 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h62))

theorem t852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h43 : W43 m) (h64 : W64 m) (h67 : W67 m) (h82 : W82 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.five21 (r1814 m) h64 h67 (Seeds.swap_first h15) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h156))
    (fun h157 => Seeds.unit66 (r415 m) (Seeds.swap_first h15) (Seeds.swap_first h157) (Seeds.swap_last h185) h82)
    (fun h158 => Seeds.six31 (r2168 m) h43 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h67)) h158 h7 (Seeds.swap_first h82) h99)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.five13 (r240 m) h25 h66 h99 h82 (Seeds.swap_last h185))
    (fun h67 => t852 ctx m h0 h7 h15 h43 h64 h67 h82 h99 h123 h185)
    (fun h68 => ctx.cL66 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h82) (Seeds.swap_last h99) h0 (Seeds.swap_last h7))
    (fun h69 => ctx.cL20 (r1934 m) h82 (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.six39 (r918 m) (Seeds.swap_last h64) h43 (Seeds.swap_first h185) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h7))

theorem t854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h82 : W82 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.five37 (r2318 m) (Seeds.swap_first h123) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h64) (Seeds.swap_first h14))
    (fun h15 => t853 ctx m h0 h7 h15 h25 h43 h64 h82 h99 h123 h185)
    (fun h16 => Seeds.unit100 (r3099 m) (Seeds.swap_last h25) h16 (Seeds.swap_first h99) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h82 : W82 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => t851 ctx m h0 h7 h25 h62 h82 h99 h185)
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => t854 ctx m h0 h7 h25 h43 h64 h82 h99 h123 h185)
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h82 : W82 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t850 ctx m h0 h7 h25 h43 h82 h98 h123 h185)
    (fun h99 => t855 ctx m h0 h7 h25 h43 h82 h99 h123 h185)
    (fun h100 => Seeds.five0 (r1704 m) (Seeds.swap_first h7) h82 (Seeds.swap_first h25) h100)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h43 : W43 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t824 ctx m h0 h7 h25 h43 h80 h123 h185)
    (fun h81 => t836 ctx m h0 h7 h25 h43 h81 h123 h185)
    (fun h82 => t856 ctx m h0 h7 h25 h43 h82 h123 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h82 : W82 m) (h123 : W123 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h67 => Seeds.unit73 (r2309 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h67) h15 h43 h82)
    (fun h68 => ctx.cL88 m h0 h7 h28 h68 h123)
    (fun h69 => ctx.cL16 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h15) (Seeds.swap_last h43))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL89 m h0 h7 h28 h71 h123)

theorem t859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h98 : W98 m) (h123 : W123 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL20 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h81) h15)
    (fun h82 => t858 ctx m h0 h7 h15 h28 h35 h43 h82 h123 h140 h156 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h140 : W140 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six35 (r966 m) (Seeds.swap_last h140) (Seeds.swap_last h35) h65 h98 (Seeds.swap_last (Seeds.swap_first h0)) h14 h43)
    (fun h15 => t859 ctx m h0 h7 h15 h28 h35 h43 h98 h123 h140 h156 h185)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => Seeds.unit60 (r3528 m) (Seeds.swap_last h123) h17 h35)

theorem t861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r1718 m) h123 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h139 => Seeds.unit98 (r281 m) (Seeds.swap_last h0) (Seeds.swap_first h28) (Seeds.swap_last h43) h65 (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h140 => t860 ctx m h0 h7 h28 h35 h43 h65 h98 h123 h140 h156 h185)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h156 : W156 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.five37 (r1598 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_first h32))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t861 ctx m h0 h7 h28 h35 h43 h65 h98 h123 h156 h185)

theorem t863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => t862 ctx m h0 h7 h28 h43 h65 h98 h123 h156 h185)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL14 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t864 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.five13 (r1134 m) (Seeds.swap_last h28) h138 (Seeds.swap_first h43) (Seeds.swap_last h17) (Seeds.swap_last h80))

theorem t865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h80 : W80 m) (h100 : W100 m) (h123 : W123 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t864 ctx m h0 h7 h28 h43 h80 h100 h123 h138)
    (fun h139 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h100 : W100 m) (h123 : W123 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => t865 ctx m h0 h7 h28 h33 h43 h80 h100 h123 h158 h185)
    (fun h81 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h82 => Seeds.unit60 (r1346 m) h123 h82 h100)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t866 ctx m h0 h7 h28 h33 h43 h100 h123 h158 h185)
    (fun h159 => Seeds.five0 (r324 m) (Seeds.swap_last h43) (Seeds.swap_last h7) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h160 => ctx.cL36 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h100 : W100 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.five37 (r1598 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_first h32))
    (fun h33 => t867 ctx m h0 h7 h28 h33 h43 h100 h123 h185)
    (fun h34 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t863 ctx m h0 h7 h28 h43 h65 h98 h123 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t868 ctx m h0 h7 h28 h43 h65 h100 h123 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t869 ctx m h0 h7 h28 h43 h65 h123 h185)

theorem t871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => t857 ctx m h0 h7 h25 h43 h123 h185)
    (fun h26 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h27 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h28 => t870 ctx m h0 h7 h28 h43 h123 h185)
    (fun h29 => Seeds.five2 (r2940 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))

theorem L140 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h43 : W43 m) (h123 : W123 m) (h185 : W185 m) : False :=
  t871 ctx m h0 h7 h43 h123 h185

theorem t872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h83 : W83 m) (h128 : W128 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL115 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h44 h33)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => Seeds.five0 (r504 m) h0 h26 (Seeds.swap_first h128) (Seeds.swap_first h161))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h29 => t872 ctx m h0 h7 h15 h29 h44 h83 h128 h139 h161)

theorem t874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => ctx.cL119 (r126 m) h7 h0 h64 h44 (Seeds.swap_first h159))
    (fun h160 => ctx.cL36 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h161 => t873 ctx m h0 h7 h15 h44 h64 h83 h121 h128 h139 h161)

theorem t875 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h44 : W44 m) (h83 : W83 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six52 (r2310 m) h139 (Seeds.swap_last h161) (Seeds.swap_last h100) (Seeds.swap_last h83) (Seeds.swap_first h121) h131 (Seeds.swap_last h29))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h29 => t875 ctx m h0 h7 h15 h29 h44 h83 h121 h131 h139 h161 h180)

theorem t877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.five13 (r3120 m) (Seeds.swap_first h64) (Seeds.swap_first h139) h180 (Seeds.swap_last h158) (Seeds.swap_last h131))
    (fun h159 => ctx.cL119 (r126 m) h7 h0 h64 h44 (Seeds.swap_first h159))
    (fun h160 => ctx.cL36 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h161 => t876 ctx m h0 h7 h15 h44 h64 h83 h121 h131 h139 h161 h180)

theorem t878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h64 : W64 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => t874 ctx m h0 h7 h15 h44 h64 h83 h121 h128 h139)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t877 ctx m h0 h7 h15 h44 h64 h83 h121 h131 h139 h180)

theorem t879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => t878 ctx m h0 h7 h15 h44 h64 h83 h121 h139 h180)
    (fun h65 => ctx.cL152 (r126 m) h7 h0 (Seeds.swap_first h65) h44 h139)

theorem t880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h34 : W34 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cK55 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_first h96))
    (fun h67 => Seeds.five13 (r488 m) h44 (Seeds.swap_last h67) (Seeds.swap_first h83) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL88 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h69 h44)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => ctx.cL89 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 (Seeds.swap_last (Seeds.swap_first h71)) h44)

theorem t881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cK55 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_first h96))
    (fun h67 => Seeds.five13 (r488 m) h44 (Seeds.swap_last h67) (Seeds.swap_first h83) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h68 => Seeds.six86 (r3008 m) (Seeds.swap_last h7) (Seeds.swap_last h35) h96 (Seeds.swap_last h68) (Seeds.swap_last (Seeds.swap_first h0)) h15)
    (fun h69 => ctx.cL88 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h69 h44)
    (fun h70 => Seeds.six5 (r1956 m) (Seeds.swap_last (Seeds.swap_first h35)) h70 h121 (Seeds.swap_last h63) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h71 => ctx.cL89 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 (Seeds.swap_last (Seeds.swap_first h71)) h44)

theorem t882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.five34 (r2198 m) (Seeds.swap_first h63) h35 h181 (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h139))
    (fun h129 => t881 ctx m h0 h7 h15 h35 h44 h63 h83 h96 h121 h129 h139 h181)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL115 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h44 h33)
    (fun h34 => t880 ctx m h0 h7 h15 h34 h44 h63 h83 h96 h139 h181)
    (fun h35 => t882 ctx m h0 h7 h15 h35 h44 h63 h83 h96 h121 h139 h181)

theorem t884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cK54 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_first h66) (Seeds.swap_last h83) h99)
    (fun h67 => Seeds.five13 (r488 m) h44 (Seeds.swap_last h67) (Seeds.swap_first h83) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h68 => L140 ctx (r852 m) h15 (Seeds.swap_first h0) h121 h68 h99)
    (fun h69 => ctx.cL88 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h69 h44)
    (fun h70 => Seeds.six6 (r48 m) h83 h131 h31 h44 h15 h139 h70)
    (fun h71 => ctx.cL89 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 (Seeds.swap_last (Seeds.swap_first h71)) h44)

theorem t885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h131 : W131 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t884 ctx m h0 h7 h15 h31 h44 h63 h83 h99 h121 h131 h139 h181)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL115 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h139 h44 h33)
    (fun h34 => ctx.cL66 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h7 (Seeds.swap_last h0))
    (fun h35 => Seeds.six28 (r2642 m) (Seeds.swap_last h15) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h83) h35 (Seeds.swap_last h26))

theorem t886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h139 : W139 m) (h158 : W158 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t885 ctx m h0 h7 h15 h26 h44 h63 h83 h99 h121 h131 h139 h181)

theorem t887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t886 ctx m h0 h7 h15 h26 h44 h63 h83 h99 h121 h139 h158 h181)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => ctx.cL36 (r2336 m) (Seeds.swap_last (Seeds.swap_first h121)) h160 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h161 => Seeds.five7 (r1800 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h44) (Seeds.swap_first h99) h161)

theorem t888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h99 : W99 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h26 => t887 ctx m h0 h7 h15 h26 h44 h63 h83 h99 h121 h139 h181)
    (fun h27 => Seeds.unit0 (r960 m) h27 h121)
    (fun h28 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h63 : W63 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => t883 ctx m h0 h7 h15 h44 h63 h83 h96 h121 h139 h181)
    (fun h97 => Seeds.six86 (r2408 m) (Seeds.swap_last h0) (Seeds.swap_last h83) h97 (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h15))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => t888 ctx m h0 h7 h15 h44 h63 h83 h99 h121 h139 h181)
    (fun h100 => Seeds.unit52 (r1730 m) (Seeds.swap_last h63) h181 (Seeds.swap_last h83) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t889 ctx m h0 h7 h15 h44 h63 h83 h121 h139 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => ctx.cL152 (r126 m) h7 h0 (Seeds.swap_first h65) h44 h139)

theorem t891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h83 : W83 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => t879 ctx m h0 h7 h15 h44 h83 h121 h139 h180)
    (fun h181 => t890 ctx m h0 h7 h15 h44 h83 h121 h139 h181)
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r1118 m) h139 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h44 : W44 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit6 (r1106 m) h139 h15 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t891 ctx m h0 h7 h15 h44 h83 h121 h139)

theorem t893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h44 : W44 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit6 (r1152 m) (Seeds.swap_last h139) h16 h83)

theorem t894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t892 ctx m h0 h7 h15 h44 h121 h139)
    (fun h16 => t893 ctx m h0 h7 h16 h44 h121 h139)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L74 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h44 : W44 m) (h121 : W121 m) (h139 : W139 m) : False :=
  t894 ctx m h0 h7 h44 h121 h139

theorem t895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h45 : W45 m) (h127 : W127 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.six26 (r126 m) (Seeds.swap_first h15) h66 h0 h45 (Seeds.swap_first h159) h127)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit66 (r1237 m) (Seeds.swap_first h26) (Seeds.swap_first h68) (Seeds.swap_first h184) (Seeds.swap_first h159))
    (fun h69 => Seeds.five3 (r32 m) h45 h15 (Seeds.swap_first h69) h159)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))

theorem t896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h45 : W45 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) (h142 : W142 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3074 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h159) h31)
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => Seeds.unit6 (r2546 m) h159 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h34 => t895 ctx m h0 h15 h26 h34 h45 h127 h159 h184)
    (fun h35 => Seeds.six8 (r1812 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h45) h96 (Seeds.swap_first h26) (Seeds.swap_last h142))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L140 ctx, L74 ctx, t896 ctx⟩

end SevenDirections.Checked.B10
