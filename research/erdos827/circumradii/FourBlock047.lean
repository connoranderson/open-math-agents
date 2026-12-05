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
import FourLabels41
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 48. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B47

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL194 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W83 m → W158 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL75 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W46 m → W123 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL206 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W123 m → W158 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL93 : ∀ m : Model G, W0 m → W7 m → W34 m → W125 m → W129 m → W139 m → False
  cL62 : ∀ m : Model G, W0 m → W7 m → W42 m → W100 m → W125 m → W139 m → False
  cL69 : ∀ m : Model G, W0 m → W7 m → W47 m → W121 m → W131 m → W138 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL99 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → W129 m → False
  ct3735 : ∀ m : Model G, W0 m → W14 m → W29 m → W33 m → W43 m → W70 m → W81 m → W98 m → W129 m → W184 m → False
  ct3736 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W33 m → W81 m → W98 m → W138 m → W160 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL72 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W98 m → False
  cL215 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W43 m → W70 m → W183 m → False
  cL283 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W121 m → W139 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL159 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W45 m → W97 m → W156 m → False
  cL26 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W126 m → W185 m → False
  cL292 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W127 m → W139 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  ct3810 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W79 m → W98 m → W130 m → False
  ct3812 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W69 m → W82 m → W98 m → W130 m → False

theorem t3737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h81 : W81 m) (h98 : W98 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL286 m h0 h7 h14 h29 h138 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.ct3736 m h0 h7 h14 h29 h33 h81 h98 h138 h160 h185)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t3737 ctx m h0 h7 h14 h29 h33 h81 h98 h138 h185)
    (fun h139 => Seeds.unit80 (r3619 m) (Seeds.swap_last h139) (Seeds.swap_last h129) h7 (Seeds.swap_first h185) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h140 => Seeds.six17 (r888 m) (Seeds.swap_first h0) h70 h140 (Seeds.swap_first h43) (Seeds.swap_last h98) h81 h14)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL214 m h0 h7 h14 h29 h70 h181)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => ctx.ct3735 m h0 h14 h29 h33 h43 h70 h81 h98 h129 h184)
    (fun h185 => t3738 ctx m h0 h7 h14 h29 h33 h43 h70 h81 h98 h129 h185)

theorem t3740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h98 : W98 m) (h129 : W129 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3739 ctx m h0 h7 h14 h29 h33 h43 h70 h81 h98 h129)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit107 (r2088 m) h29 h98 (Seeds.swap_first h7) h129 (Seeds.swap_last h83))

theorem t3741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h98 : W98 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit92 (r1423 m) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h29)) h43 (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3740 ctx m h0 h7 h14 h29 h33 h43 h70 h98 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h70 : W70 m) (h98 : W98 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3741 ctx m h0 h7 h14 h29 h33 h43 h70 h98)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem L72 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h70 : W70 m) (h98 : W98 m) : False :=
  t3742 ctx m h0 h7 h14 h29 h43 h70 h98

theorem t3743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h83 : W83 m) (h122 : W122 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.six5 (r2162 m) h43 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h122) h183 h29 (Seeds.swap_first h33))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => L72 ctx m h0 h7 h14 h29 h43 h70 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit66 (r3 m) h100 h140 h122 h29)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h83 : W83 m) (h129 : W129 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL233 m h0 h7 h33 h43 h120 h183)
    (fun h121 => ctx.cL6 (r2582 m) h183 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h122 => t3743 ctx m h0 h7 h14 h29 h33 h43 h70 h83 h122 h140 h183)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL281 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h83 : W83 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit73 (r2525 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h33) (Seeds.swap_first h43) h138 h14)
    (fun h139 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h140 => t3744 ctx m h0 h7 h14 h29 h33 h43 h70 h83 h129 h140 h183)
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h83 : W83 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit92 (r2777 m) (Seeds.swap_first h33) (Seeds.swap_last h14) (Seeds.swap_last h43) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h70)) h29)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3745 ctx m h0 h7 h14 h29 h33 h43 h70 h83 h129 h183)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => t3746 ctx m h0 h7 h14 h29 h33 h43 h70 h83 h183)

theorem t3748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h70 : W70 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3747 ctx m h0 h7 h14 h29 h33 h43 h70 h183)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => ctx.cL8 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem L215 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h43 : W43 m) (h70 : W70 m) (h183 : W183 m) : False :=
  t3748 ctx m h0 h7 h14 h29 h43 h70 h183

theorem t3749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h121 : W121 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => ctx.cL182 (r1272 m) (Seeds.swap_last h46) (Seeds.swap_last h139) (Seeds.swap_first h14) h7 (Seeds.swap_last h121) (Seeds.swap_last h63))
    (fun h64 => ctx.cL99 (r126 m) h7 h0 (Seeds.swap_last h14) h64 (Seeds.swap_first h29) h121 h139)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L283 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h121 : W121 m) (h139 : W139 m) : False :=
  t3749 ctx m h0 h7 h14 h29 h46 h121 h139

theorem t3750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch30 m
    (fun h180 => Seeds.six52 (r1832 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h61) (Seeds.swap_first h66) (Seeds.swap_first h31) h124 (Seeds.swap_last (Seeds.swap_first h7)) h180)
    (fun h181 => ctx.cL20 (r542 m) h98 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h183 => ctx.cL164 (r252 m) h31 (Seeds.swap_last h0) h66 h14 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3750 ctx m h0 h7 h14 h29 h31 h61 h66 h83 h98 h124 h127)
    (fun h62 => Seeds.six26 (r2288 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h31) (Seeds.swap_last h62) h83 h14)
    (fun h63 => ctx.cL62 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h63) (Seeds.swap_last h7))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit59 (r1056 m) h83 h127 h14 (Seeds.swap_last h122) (Seeds.swap_first h31))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t3751 ctx m h0 h7 h14 h29 h31 h66 h83 h98 h124 h127)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3752 ctx m h0 h7 h14 h29 h31 h66 h83 h98 h127)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.six49 (r3176 m) (Seeds.swap_last h34) (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t3754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.six1 (r32 m) (Seeds.swap_first h180) (Seeds.swap_first h130) h31 h7 h98 h66)
    (fun h181 => ctx.cL20 (r542 m) h98 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit78 (r4802 m) h31 (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h139) h130 (Seeds.swap_first h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r248 m) h31 h42 (Seeds.swap_first h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3754 ctx m h0 h7 h31 h66 h83 h98 h130 h139 h160)
    (fun h161 => ctx.cL164 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h0 (Seeds.swap_first h130) (Seeds.swap_first h161))

theorem t3756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r2777 m) h66 h42 (Seeds.swap_first h138))
    (fun h139 => t3755 ctx m h0 h7 h14 h29 h31 h42 h66 h83 h98 h130 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six4 (r1710 m) (Seeds.swap_last h130) h141 (Seeds.swap_last h83) h98 (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit59 (r353 m) (Seeds.swap_first h138) (Seeds.swap_last h31) (Seeds.swap_first h45) h66 h29)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six4 (r1710 m) (Seeds.swap_last h130) h141 (Seeds.swap_last h83) h98 (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t3756 ctx m h0 h7 h14 h29 h31 h42 h66 h83 h98 h130)
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t3757 ctx m h0 h7 h14 h29 h31 h45 h66 h83 h98 h130)
    (fun h46 => Seeds.six5 (r126 m) h130 h66 h46 (Seeds.swap_last h98) (Seeds.swap_last h14) h0)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3759 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h62 => ctx.cL138 (r84 m) (Seeds.swap_last h42) h14 h33 h7 (Seeds.swap_last h66) h62)
    (fun h63 => ctx.cL93 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h63) (Seeds.swap_last h7) (Seeds.swap_first h29))
    (fun h64 => Seeds.six14 (r1710 m) h98 (Seeds.swap_first h7) (Seeds.swap_last h83) (Seeds.swap_last h130) (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3760 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit111 (r652 m) h98 (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h180)) h7 (Seeds.swap_first h33) (Seeds.swap_last h139))
    (fun h181 => ctx.cL20 (r542 m) h98 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => t3759 ctx m h7 h14 h29 h33 h42 h66 h83 h98 h130 h139 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r2777 m) h66 h42 (Seeds.swap_first h138))
    (fun h139 => t3760 ctx m h7 h14 h29 h33 h42 h66 h83 h98 h130 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six4 (r1710 m) (Seeds.swap_last h130) h141 (Seeds.swap_last h83) h98 (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.six0 (r56 m) h7 h66 h138 h157 (Seeds.swap_last h98) h43 (Seeds.swap_first h130))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six4 (r1710 m) (Seeds.swap_last h130) h141 (Seeds.swap_last h83) h98 (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3763 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six69 (r1622 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h183) h161 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h33) (Seeds.swap_first h138) (Seeds.swap_last h83) (Seeds.swap_first h61))
    (fun h62 => Seeds.five6 (r1640 m) h130 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h0) (Seeds.swap_first h62) (Seeds.swap_first h161))
    (fun h63 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)
    (fun h64 => Seeds.six14 (r1710 m) h98 (Seeds.swap_first h7) (Seeds.swap_last h83) (Seeds.swap_last h130) (Seeds.swap_last h14) (Seeds.swap_first h66) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r617 m) h33 h138 (Seeds.swap_first h180))
    (fun h181 => ctx.cL20 (r542 m) h98 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit6 (r206 m) (Seeds.swap_last h66) (Seeds.swap_last h98) (Seeds.swap_last h182))
    (fun h183 => t3763 ctx m h0 h7 h14 h29 h33 h66 h83 h98 h130 h138 h161 h183)
    (fun h184 => ctx.cL143 (r2700 m) h184 (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => t3764 ctx m h0 h7 h14 h29 h33 h43 h66 h83 h98 h130 h138 h161)
    (fun h139 => Seeds.six72 (r2952 m) h0 (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last (Seeds.swap_first h139)) h14 (Seeds.swap_last h98) h161)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six4 (r1710 m) (Seeds.swap_last h130) h141 (Seeds.swap_last h83) h98 (Seeds.swap_first h66) (Seeds.swap_first h7) (Seeds.swap_last h14))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t3762 ctx m h0 h7 h14 h43 h66 h83 h98 h130 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six66 (r3852 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h14)) h0)
    (fun h161 => t3765 ctx m h0 h7 h14 h29 h33 h43 h66 h83 h98 h130 h161)

theorem t3767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t3761 ctx m h0 h7 h14 h29 h33 h42 h66 h83 h98 h130)
    (fun h43 => t3766 ctx m h0 h7 h14 h29 h33 h43 h66 h83 h98 h130)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.six5 (r126 m) h130 h66 h46 (Seeds.swap_last h98) (Seeds.swap_last h14) h0)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3758 ctx m h0 h7 h14 h29 h31 h66 h83 h98 h130)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3767 ctx m h0 h7 h14 h29 h33 h66 h83 h98 h130)
    (fun h34 => Seeds.six25 (r806 m) h14 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h34 (Seeds.swap_last h98))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t3769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t3753 ctx m h0 h7 h14 h29 h66 h83 h98 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit107 (r2088 m) h29 h98 (Seeds.swap_first h7) h129 (Seeds.swap_last h83))
    (fun h130 => t3768 ctx m h0 h7 h14 h29 h66 h83 h98 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L92 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h83 : W83 m) (h98 : W98 m) : False :=
  t3769 ctx m h0 h7 h14 h29 h66 h83 h98

theorem t3770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h97 : W97 m) (h156 : W156 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => ctx.cL296 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h29) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h156) h14)

theorem L159 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h45 : W45 m) (h97 : W97 m) (h156 : W156 m) : False :=
  t3770 ctx m h0 h7 h14 h31 h45 h97 h156

theorem t3771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h99 : W99 m) (h126 : W126 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h26 => Seeds.six74 (r294 m) (Seeds.swap_first h126) (Seeds.swap_first h141) h79 (Seeds.swap_last h26) (Seeds.swap_last h0) (Seeds.swap_last h185) (Seeds.swap_last h14))
    (fun h27 => ctx.cL270 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h27) (Seeds.swap_first h70) h126 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h28 => ctx.cL103 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_last h79) (Seeds.swap_last h31) h7 h28)
    (fun h29 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))

theorem t3772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) (h141 : W141 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t3771 ctx m h0 h7 h14 h31 h70 h79 h99 h126 h141 h185)
    (fun h100 => Seeds.unit100 (r2512 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h141))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL265 (r26 m) (Seeds.swap_last h0) h31 h14 h70 h139 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h140 => ctx.cL69 (r1238 m) h140 (Seeds.swap_last h126) (Seeds.swap_first h31) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h141 => t3772 ctx m h0 h7 h14 h31 h70 h79 h126 h141 h158 h185)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit61 (r694 m) (Seeds.swap_first h70) (Seeds.swap_last h31) h14 (Seeds.swap_last h126) (Seeds.swap_first h156))
    (fun h157 => Seeds.five2 (r3914 m) (Seeds.swap_first h185) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => t3773 ctx m h0 h7 h14 h31 h70 h79 h126 h158 h185)
    (fun h159 => Seeds.unit60 (r2045 m) h79 h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h81 : W81 m) (h124 : W124 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.six5 (r3362 m) (Seeds.swap_first h70) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.six74 (r3968 m) (Seeds.swap_last h124) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h0) (Seeds.swap_first h140))
    (fun h99 => ctx.cL20 (r1928 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h99))
    (fun h100 => ctx.cL134 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h81) (Seeds.swap_first h185) (Seeds.swap_first h100) h0)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL20 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h122 => ctx.cL3 (r878 m) h126 h122 (Seeds.swap_first h7) (Seeds.swap_first h185))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t3775 ctx m h0 h7 h14 h31 h70 h81 h124 h140 h185)
    (fun h125 => ctx.cL233 (r3194 m) (Seeds.swap_last (Seeds.swap_first h81)) h185 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h125)) h70 (Seeds.swap_last h31))

theorem t3777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL265 (r26 m) (Seeds.swap_last h0) h31 h14 h70 h139 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h140 => t3776 ctx m h0 h7 h14 h31 h70 h81 h126 h140 h185)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3774 ctx m h0 h7 h14 h31 h70 h79 h126 h185)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3777 ctx m h0 h7 h14 h31 h70 h81 h126 h185)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L26 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h126 : W126 m) (h185 : W185 m) : False :=
  t3778 ctx m h0 h7 h14 h31 h70 h126 h185

theorem t3779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h63 : W63 m) (h71 : W71 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL297 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h81) (Seeds.swap_last h139) h0 h63)
    (fun h82 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.five0 (r2534 m) h71 (Seeds.swap_last (Seeds.swap_first h127)) h83 (Seeds.swap_last (Seeds.swap_first h139)))

theorem t3780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h124 : W124 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six25 (r966 m) (Seeds.swap_first h31) h71 h127 h14 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t3779 ctx m h0 h7 h14 h63 h71 h127 h139)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t3781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h127 : W127 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => t3780 ctx m h0 h7 h14 h31 h71 h124 h127 h139)
    (fun h125 => Seeds.unit6 (r2558 m) h125 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem L292 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h71 : W71 m) (h127 : W127 m) (h139 : W139 m) : False :=
  t3781 ctx m h0 h7 h14 h31 h71 h127 h139

theorem t3782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL117 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h66) (Seeds.swap_last h65) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h67 => L72 ctx (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h67 h46 (Seeds.swap_last h98))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL305 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h139) (Seeds.swap_first h130) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL52 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h139) (Seeds.swap_last h0) (Seeds.swap_first h7))

theorem t3783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => ctx.cL16 (r1874 m) (Seeds.swap_last h81) h180 h96 (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h97 => ctx.cL143 (r480 m) h14 h33 (Seeds.swap_last h97) (Seeds.swap_last h139) (Seeds.swap_last h180))
    (fun h98 => t3782 ctx m h0 h7 h14 h33 h46 h65 h98 h130 h139 h180)
    (fun h99 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => ctx.cL134 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_first h160) (Seeds.swap_first h101) h7)

theorem t3784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => Seeds.unit80 (r1727 m) h139 (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t3783 ctx m h0 h7 h14 h33 h46 h65 h81 h130 h139 h160 h180)

theorem t3785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h81 : W81 m) (h121 : W121 m) (h130 : W130 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL37 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) h96 (Seeds.swap_last h7) (Seeds.swap_first h81) (Seeds.swap_last h130))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six74 (r198 m) (Seeds.swap_first h121) (Seeds.swap_first h160) h98 (Seeds.swap_last h14) h0 (Seeds.swap_first h185) (Seeds.swap_last h26))
    (fun h99 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => ctx.cL134 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_first h160) (Seeds.swap_first h101) h7)

theorem t3786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL158 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_first h130) (Seeds.swap_first h185) (Seeds.swap_last h120))
    (fun h121 => t3785 ctx m h0 h7 h14 h26 h33 h46 h65 h81 h121 h130 h160 h185)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h124 => ctx.cL20 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL103 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h14 h61 h81)
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => Seeds.unit80 (r1727 m) h139 (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t3786 ctx m h0 h7 h14 h26 h33 h46 h65 h81 h130 h139 h160 h185)

theorem t3788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h61 : W61 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL52 (r158 m) h66 h61 h81 (Seeds.swap_first h28) (Seeds.swap_first h185) (Seeds.swap_last h160))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL305 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h139) (Seeds.swap_first h130) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL52 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h139) (Seeds.swap_last h0) (Seeds.swap_first h7))

theorem t3789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h65 : W65 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL158 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_first h130) (Seeds.swap_first h185) (Seeds.swap_last h120))
    (fun h121 => Seeds.six66 (r3276 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h124 => ctx.cL20 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t3790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3788 ctx m h0 h7 h14 h28 h33 h46 h61 h81 h130 h139 h160 h185)
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => Seeds.unit80 (r1727 m) h139 (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t3789 ctx m h0 h7 h14 h28 h33 h46 h65 h81 h130 h139 h160 h185)

theorem t3791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h26 => t3787 ctx m h0 h7 h14 h26 h33 h46 h81 h130 h139 h160 h185)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => t3790 ctx m h0 h7 h14 h28 h33 h46 h81 h130 h139 h160 h185)
    (fun h29 => ctx.cL80 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h139) (Seeds.swap_last h81) (Seeds.swap_last h33) (Seeds.swap_last h29))

theorem t3792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t3784 ctx m h0 h7 h14 h33 h46 h81 h130 h139 h160 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => t3791 ctx m h0 h7 h14 h33 h46 h81 h130 h139 h160 h185)

theorem t3793 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h67 : W67 m) (h130 : W130 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit61 (r1364 m) (Seeds.swap_first h161) (Seeds.swap_last h33) h46 (Seeds.swap_last h97) (Seeds.swap_first h67))
    (fun h98 => Seeds.six17 (r1584 m) (Seeds.swap_first h7) h46 h130 (Seeds.swap_first h67) h98 h33 (Seeds.swap_last h14))
    (fun h99 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t3794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h124 : W124 m) (h130 : W130 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.five35 (r1688 m) (Seeds.swap_first h66) (Seeds.swap_last h124) (Seeds.swap_last h14) (Seeds.swap_first h139) (Seeds.swap_first h46))
    (fun h67 => t3793 ctx m h7 h14 h33 h46 h67 h130 h161)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL305 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h139) (Seeds.swap_first h130) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL52 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h139) (Seeds.swap_last h0) (Seeds.swap_first h7))

theorem t3795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit52 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h120) (Seeds.swap_first h130))
    (fun h121 => ctx.cL206 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) h161 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h130) (Seeds.swap_first h0))
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL219 (r126 m) h7 h0 (Seeds.swap_last h14) h81 h33 h123)
    (fun h124 => t3794 ctx m h0 h7 h14 h33 h46 h124 h130 h139 h161)
    (fun h125 => ctx.cL20 (r3272 m) (Seeds.swap_first h125) (Seeds.swap_last h161) (Seeds.swap_last h130))

theorem t3796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h81 : W81 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33))
    (fun h160 => t3792 ctx m h0 h7 h14 h33 h46 h81 h130 h139 h160)
    (fun h161 => t3795 ctx m h0 h7 h14 h33 h46 h81 h130 h139 h161)

theorem t3797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL281 (r2726 m) (Seeds.swap_last h184) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h121 => ctx.cL233 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_first h46) (Seeds.swap_last h96) (Seeds.swap_first h130) h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.five35 (r1688 m) (Seeds.swap_first h66) (Seeds.swap_last h124) (Seeds.swap_last h14) (Seeds.swap_first h139) (Seeds.swap_first h46))
    (fun h125 => ctx.cL190 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h125 h66 (Seeds.swap_last h64))

theorem t3798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h66 : W66 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => t3797 ctx m h0 h7 h14 h33 h46 h64 h66 h96 h130 h139 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit60 (r624 m) h64 h130 h161)

theorem t3799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => ctx.cL243 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h139) (Seeds.swap_last h96) h63)
    (fun h64 => t3798 ctx m h0 h7 h14 h33 h46 h64 h66 h96 h130 h139 h184)
    (fun h65 => ctx.cL75 (r2222 m) (Seeds.swap_first h96) h65 h66 (Seeds.swap_first h33) (Seeds.swap_last h0) h83)

theorem t3800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit6 (r152 m) h66 h96 h180)
    (fun h181 => ctx.cL20 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => t3799 ctx m h0 h7 h14 h33 h46 h66 h83 h96 h130 h139 h184)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h97 : W97 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL242 (r272 m) h61 h66 (Seeds.swap_last h0) h29 (Seeds.swap_last h7) (Seeds.swap_first h46))
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => ctx.cL140 (r1688 m) h63 (Seeds.swap_first h66) (Seeds.swap_last h130) h97 (Seeds.swap_first h46))
    (fun h64 => Seeds.unit6 (r1814 m) h64 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h97 : W97 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h160) h25)
    (fun h26 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => Seeds.six26 (r3852 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h97) (Seeds.swap_first h28) h0)
    (fun h29 => t3801 ctx m h0 h7 h14 h29 h33 h46 h66 h97 h130)

theorem t3803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h97 : W97 m) (h130 : W130 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL141 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h139) (Seeds.swap_last h181) (Seeds.swap_last h33) (Seeds.swap_last h159))
    (fun h160 => t3802 ctx m h0 h7 h14 h33 h46 h66 h97 h130 h160)
    (fun h161 => Seeds.five0 (r1838 m) h130 (Seeds.swap_last (Seeds.swap_first h66)) h161 (Seeds.swap_last (Seeds.swap_first h97)))

theorem t3804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => ctx.cL11 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_first h66) h0 (Seeds.swap_first h97))
    (fun h181 => t3803 ctx m h0 h7 h14 h33 h46 h66 h97 h130 h139 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => ctx.cL194 (r3896 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h7))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h66 : W66 m) (h83 : W83 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => t3800 ctx m h0 h7 h14 h33 h46 h66 h83 h96 h130 h139)
    (fun h97 => t3804 ctx m h0 h7 h14 h33 h46 h66 h83 h97 h130 h139)
    (fun h98 => Seeds.six5 (r126 m) h130 h66 h46 (Seeds.swap_last h98) (Seeds.swap_last h14) h0)
    (fun h99 => ctx.cL20 (r1214 m) h46 (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h83 : W83 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => t3805 ctx m h0 h7 h14 h33 h46 h66 h83 h130 h139)
    (fun h67 => ctx.cL68 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h130 h67 (Seeds.swap_first h83))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL305 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h33) (Seeds.swap_last h139) (Seeds.swap_first h130) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL52 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h139) (Seeds.swap_last h0) (Seeds.swap_first h7))

theorem t3807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL14 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h139) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t3796 ctx m h0 h7 h14 h33 h46 h81 h130 h139)
    (fun h82 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => t3806 ctx m h0 h7 h14 h33 h46 h83 h130 h139)

theorem L249 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h46 : W46 m) (h130 : W130 m) (h139 : W139 m) : False :=
  t3807 ctx m h0 h7 h14 h33 h46 h130 h139

theorem t3808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h130 : W130 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL74 (r2192 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_first h33) h79 (Seeds.swap_last h14))
    (fun h62 => ctx.cL115 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h69) (Seeds.swap_last h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.six33 (r3084 m) (Seeds.swap_first h141) (Seeds.swap_last h33) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h65 => ctx.cL143 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h157) (Seeds.swap_last h0) (Seeds.swap_last h130))

theorem t3809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t3808 ctx m h0 h7 h14 h33 h47 h69 h79 h98 h130 h141 h157)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL11 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_first h79) (Seeds.swap_last h159))
    (fun h160 => ctx.cL74 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h14))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t3810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => t3809 ctx m h0 h7 h14 h33 h47 h69 h79 h98 h130 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL52 (r2168 m) (Seeds.swap_first h25) (Seeds.swap_first h33) h98 (Seeds.swap_last (Seeds.swap_first h130)) h47 (Seeds.swap_last h139))
    (fun h26 => ctx.cL216 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_last h139) h0 h26)
    (fun h27 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h28 => ctx.cL45 m h0 h7 h14 h28 h33 h69)
    (fun h29 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t3812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h47 : W47 m) (h69 : W69 m) (h82 : W82 m) (h98 : W98 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h139 => t3811 ctx m h0 h7 h14 h33 h47 h69 h82 h98 h130 h139)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.six25 (r198 m) h82 (Seeds.swap_last h141) h7 (Seeds.swap_first h47) (Seeds.swap_last h14) (Seeds.swap_last h130))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L72 ctx, L215 ctx, L283 ctx, L92 ctx, L159 ctx, L26 ctx, L292 ctx, L249 ctx, t3810 ctx, t3812 ctx⟩

end SevenDirections.Checked.B47
