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
import FourLabels25
import FourLabels26
import FourLabels27
import FourLabels28
import FourLabels29
import FourLabels30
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

/-! Conditional deductions for the seven-point chord proof, block 37. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B36

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL43 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W67 m → W122 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL19 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W121 m → W138 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  ct2875 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W44 m → W79 m → W142 m → W158 m → W185 m → False
  ct2879 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W44 m → W79 m → W158 m → W185 m → False
  ct2880 : ∀ m : Model G, W0 m → W16 m → W28 m → W33 m → W44 m → W79 m → W126 m → W142 m → W158 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL237 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W158 m → W185 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL77 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W123 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  ct2926 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → W180 m → False
  ct2957 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → W181 m → False
  ct2958 : ∀ m : Model G, W0 m → W7 m → W79 m → W120 m → W161 m → W184 m → False
  ct2959 : ∀ m : Model G, W0 m → W7 m → W17 m → W28 m → W65 m → W120 m → W129 m → W139 m → W161 m → W184 m → False

theorem t2881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h79 : W79 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.ct2880 m h0 h16 h28 h33 h44 h79 h126 h142 h158 h185)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit72 (r3515 m) (Seeds.swap_last h142) (Seeds.swap_last h33) h129 (Seeds.swap_last (Seeds.swap_first h28)) h185)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit66 (r507 m) h28 (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t2882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct2879 m h0 h7 h16 h28 h31 h44 h79 h158 h185)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t2881 ctx m h0 h7 h16 h28 h33 h44 h79 h142 h158 h185)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL138 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t2883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.ct2875 m h0 h7 h15 h28 h44 h79 h142 h158 h185)
    (fun h16 => t2882 ctx m h0 h7 h16 h28 h44 h79 h142 h158 h185)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t2884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t2883 ctx m h0 h7 h28 h44 h79 h142 h158 h185)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2884 ctx m h0 h7 h28 h44 h79 h158 h185)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem L237 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h158 : W158 m) (h185 : W185 m) : False :=
  t2885 ctx m h0 h7 h28 h44 h158 h185

theorem t2886 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) : False :=
  branch20 m
    (fun h120 => Seeds.six7 (r272 m) (Seeds.swap_first h46) (Seeds.swap_first h120) (Seeds.swap_first h15) (Seeds.swap_last h0) (Seeds.swap_last h7) h66 h80)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h124 => Seeds.five36 (r1682 m) (Seeds.swap_first h66) (Seeds.swap_last h124) h80 (Seeds.swap_last h28) h46)
    (fun h125 => Seeds.five7 (r4086 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h61) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t2887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h99 : W99 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => t2886 ctx m h0 h7 h15 h28 h46 h61 h66 h80)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL36 (r1212 m) h46 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h69))
    (fun h70 => Seeds.five40 (r2642 m) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h184) (Seeds.swap_last h28) (Seeds.swap_last h15))
    (fun h71 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t2888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h181 => ctx.cL191 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h181) (Seeds.swap_last h80) (Seeds.swap_first h15))
    (fun h182 => ctx.cL20 (r3924 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h80) (Seeds.swap_first h61))
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => t2887 ctx m h0 h7 h15 h28 h46 h61 h80 h99 h184)
    (fun h185 => Seeds.unit52 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h99 (Seeds.swap_last h185) (Seeds.swap_last h80))

theorem t2889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.six19 (r200 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_first h120) h61 (Seeds.swap_last h31) h17 (Seeds.swap_first h28))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h124 => ctx.cL235 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h125 => Seeds.five7 (r4086 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h61) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t2890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h69 : W69 m) (h80 : W80 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2889 ctx m h0 h7 h17 h28 h31 h46 h61 h80 h99 h161)
    (fun h32 => ctx.cL4 (r3312 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h17))
    (fun h33 => ctx.cL14 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit6 (r1758 m) (Seeds.swap_last h69) (Seeds.swap_last h17) (Seeds.swap_last h35))

theorem t2891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h99 : W99 m) (h161 : W161 m) : False :=
  branch11 m
    (fun h66 => Seeds.five35 (r3756 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => t2890 ctx m h0 h7 h17 h28 h46 h61 h69 h80 h99 h161)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t2892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r239 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h7) (Seeds.swap_first h46) h61 h17)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2522 m) h99 h159)
    (fun h160 => Seeds.unit60 (r1377 m) h160 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h161 => t2891 ctx m h0 h7 h17 h28 h46 h61 h80 h99 h161)

theorem t2893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t2888 ctx m h0 h7 h15 h28 h46 h61 h80 h99)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t2892 ctx m h0 h7 h17 h28 h46 h61 h80 h99)

theorem t2894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h99 : W99 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2893 ctx m h0 h7 h28 h46 h61 h80 h99)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem L294 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h99 : W99 m) : False :=
  t2894 ctx m h0 h7 h28 h46 h80 h99

theorem t2895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => ctx.cL78 (r126 m) h7 h0 h17 h28 h97 h123)
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => L294 ctx m h0 h7 h28 h46 h80 h99)
    (fun h100 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => ctx.cL74 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 h46 h28)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t2895 ctx m h0 h7 h17 h28 h46 h80 h123)

theorem L77 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h46 : W46 m) (h80 : W80 m) (h123 : W123 m) : False :=
  t2896 ctx m h0 h7 h28 h46 h80 h123

theorem t2897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h79 : W79 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.five36 (r176 m) h79 h0 h47 (Seeds.swap_first h121) (Seeds.swap_last h160))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.five2 (r3408 m) (Seeds.swap_last (Seeds.swap_first h141)) h47 (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => ctx.cL165 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) h141 h47)

theorem t2898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit107 (r2872 m) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h160) (Seeds.swap_last h0))
    (fun h16 => Seeds.six67 (r1200 m) h7 h16 h63 (Seeds.swap_last (Seeds.swap_first h47)) h28 (Seeds.swap_first h80) (Seeds.swap_first h160))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2897 ctx m h0 h28 h47 h63 h79 h141 h160)
    (fun h80 => t2898 ctx m h0 h7 h28 h47 h63 h80 h160)
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h67 : W67 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five21 (r3240 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => ctx.cL86 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 h130 (Seeds.swap_first h67) (Seeds.swap_last h28) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL311 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) h180 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h67 => t2900 ctx m h0 h7 h28 h47 h65 h67 h120 h130 h141)
    (fun h68 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t2902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h141 : W141 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL276 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h180 h127 (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h128 => ctx.cL163 m h0 h7 h47 h128 h141)
    (fun h129 => ctx.cL20 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => t2901 ctx m h0 h7 h28 h47 h65 h120 h130 h141 h160 h180)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t2903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.unit107 (r3586 m) (Seeds.swap_first h32) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h185) (Seeds.swap_last h7))
    (fun h16 => ctx.cL186 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last h65))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h141 : W141 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.five40 (r3384 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h160)) h185 (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h32 => t2903 ctx m h0 h7 h28 h32 h47 h65 h120 h127 h185)
    (fun h33 => Seeds.five13 (r962 m) h33 h120 h160 h141 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h141 : W141 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t2904 ctx m h0 h7 h28 h47 h65 h120 h127 h141 h160 h185)
    (fun h128 => ctx.cL163 m h0 h7 h47 h128 h141)
    (fun h129 => ctx.cL20 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => ctx.cL276 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h7) h130 h185 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t2906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h120 : W120 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t2902 ctx m h0 h7 h28 h47 h65 h120 h141 h160 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL20 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) h120)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => t2905 ctx m h0 h7 h28 h47 h65 h120 h141 h160 h185)

theorem t2907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit111 (r2828 m) (Seeds.swap_first h121) (Seeds.swap_last h28) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h97 => Seeds.unit72 (r623 m) (Seeds.swap_first h47) (Seeds.swap_last h121) (Seeds.swap_first h160) (Seeds.swap_last h0) (Seeds.swap_last h97))
    (fun h98 => ctx.cL286 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h121)) h98 (Seeds.swap_last (Seeds.swap_first h141)) h47)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t2908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t2907 ctx m h0 h7 h28 h47 h65 h121 h130 h141 h160 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL184 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0))

theorem t2909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h121 : W121 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r2043 m) h121 h141 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h160) h47)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL163 m h0 h7 h47 h128 h141)
    (fun h129 => ctx.cL20 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => t2908 ctx m h0 h7 h28 h47 h65 h121 h130 h141 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t2910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h65 : W65 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => t2906 ctx m h0 h7 h28 h47 h65 h120 h141 h160)
    (fun h121 => t2909 ctx m h0 h7 h28 h47 h65 h121 h141 h160)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => Seeds.five2 (r3408 m) (Seeds.swap_last (Seeds.swap_first h141)) h47 (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h123))
    (fun h124 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL82 (r126 m) h7 h0 h61 h28 h141 h160)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t2899 ctx m h0 h7 h28 h47 h63 h141 h160)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2910 ctx m h0 h7 h28 h47 h65 h141 h160)

theorem L240 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h47 : W47 m) (h141 : W141 m) (h160 : W160 m) : False :=
  t2911 ctx m h0 h7 h28 h47 h141 h160

theorem t2912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h35 : W35 m) (h80 : W80 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cK55 (r896 m) (Seeds.swap_last h120) h139 h127 h161 h180)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => ctx.cL87 (r872 m) h120 h127 (Seeds.swap_first h0) h141 (Seeds.swap_last h28) (Seeds.swap_last h35))
    (fun h142 => Seeds.unit59 (r956 m) (Seeds.swap_last h97) h120 (Seeds.swap_first h161) (Seeds.swap_first h0) h142)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => t2912 ctx m h0 h28 h35 h80 h97 h120 h127 h161 h180)
    (fun h81 => ctx.cL276 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h28) (Seeds.swap_first h81) (Seeds.swap_first h180) (Seeds.swap_first h70))
    (fun h82 => ctx.cL281 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h180) (Seeds.swap_last h82) (Seeds.swap_first h127))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h97 : W97 m) (h120 : W120 m) (h127 : W127 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit52 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h65) (Seeds.swap_first h180) h66)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => t2913 ctx m h0 h7 h28 h35 h65 h70 h97 h120 h127 h161 h180)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t2915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => t2914 ctx m h0 h7 h28 h35 h65 h97 h120 h127 h161 h180)
    (fun h98 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h127 : W127 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t2915 ctx m h0 h7 h28 h35 h65 h120 h127 h161 h180)

theorem t2917 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h82 : W82 m) (h97 : W97 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r1520 m) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h128) (Seeds.swap_first h120) (Seeds.swap_first h15) h82)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.six37 (r2942 m) (Seeds.swap_first h180) (Seeds.swap_first h28) (Seeds.swap_last h161) (Seeds.swap_last h44) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit74 (r3587 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t2918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h97 : W97 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => t2917 ctx m h0 h7 h15 h28 h65 h82 h97 h120 h128 h161 h180)
    (fun h83 => ctx.cL20 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65)

theorem t2919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h68 : W68 m) (h100 : W100 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six28 (r2234 m) h15 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.five24 (r1638 m) (Seeds.swap_last (Seeds.swap_first h15)) h82 (Seeds.swap_last h65) (Seeds.swap_last h28) (Seeds.swap_first h100))
    (fun h83 => ctx.cL20 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65)

theorem t2920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h100 : W100 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2919 ctx m h0 h7 h15 h28 h31 h65 h68 h100 h128 h161 h180)
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => Seeds.unit60 (r3533 m) h180 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => t2918 ctx m h0 h7 h15 h28 h65 h68 h97 h120 h128 h161 h180)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t2920 ctx m h0 h7 h15 h28 h65 h68 h100 h120 h128 h161 h180)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL43 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) h17 h68 (Seeds.swap_first h139))
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.six11 (r3774 m) h120 (Seeds.swap_last h28) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h161) (Seeds.swap_last h139))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r3632 m) (Seeds.swap_first h68) (Seeds.swap_first h83) h65)

theorem t2923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t2922 ctx m h0 h7 h17 h28 h65 h68 h120 h128 h139 h161)
    (fun h140 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h141 => ctx.cL139 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) h180 h128 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => t2921 ctx m h0 h7 h15 h28 h65 h68 h120 h128 h161 h180)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => t2923 ctx m h0 h7 h17 h28 h65 h68 h120 h128 h161 h180)

theorem t2925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h128 : W128 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t2924 ctx m h0 h7 h28 h65 h68 h120 h128 h161 h180)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t2926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t2916 ctx m h0 h7 h28 h65 h120 h127 h161 h180)
    (fun h128 => t2925 ctx m h0 h7 h28 h65 h120 h128 h161 h180)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => Seeds.unit61 (r2046 m) (Seeds.swap_last h131) (Seeds.swap_first h120) h180 (Seeds.swap_last h161) h28)

theorem t2927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h83 : W83 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.six33 (r746 m) h28 h66 h33 h181 h139 h65 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h67 => ctx.cL134 (r3180 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h139) (Seeds.swap_last h161) (Seeds.swap_first h67))
    (fun h68 => ctx.cL17 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) (Seeds.swap_first h129) h120 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => ctx.cL11 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h65))
    (fun h71 => Seeds.five13 (r3974 m) (Seeds.swap_first h71) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h120))

theorem t2928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cL143 (r2436 m) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h65) h139 (Seeds.swap_first h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.six35 (r2460 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h120) (Seeds.swap_last h82) (Seeds.swap_first h139) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161))
    (fun h83 => t2927 ctx m h0 h28 h33 h65 h83 h120 h129 h139 h161 h181)

theorem t2929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h65 : W65 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => ctx.cL143 (r2436 m) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h65) h139 (Seeds.swap_first h80))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit107 (r2875 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h139)) h65 h35 (Seeds.swap_first h120))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => t2928 ctx m h0 h7 h28 h33 h65 h120 h129 h139 h161 h181)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => t2929 ctx m h0 h7 h35 h65 h120 h129 h139 h181)

theorem t2931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h80 : W80 m) (h120 : W120 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL70 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_last h80) (Seeds.swap_first h31))
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => Seeds.six37 (r746 m) h131 h28 h120 h7 h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h161))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h131 : W131 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => t2931 ctx m h0 h7 h28 h65 h80 h120 h131 h161)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.six28 (r3290 m) (Seeds.swap_last h0) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t2933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h139 : W139 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL20 (r3206 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h139) (Seeds.swap_first h127))
    (fun h128 => Seeds.six25 (r1824 m) (Seeds.swap_first h139) h161 h181 h128 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h28))
    (fun h129 => t2930 ctx m h0 h7 h28 h65 h120 h129 h139 h161 h181)
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => t2932 ctx m h0 h7 h28 h65 h120 h131 h139 h161 h181)

theorem t2934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t2935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h83 : W83 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2934 ctx m h0 h7 h14 h28 h31 h120 h140 h161)
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => Seeds.six16 (r2942 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h42 h83 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h33))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL49 m h0 h7 h14 h28 h79 h120)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.five35 (r3270 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h181) (Seeds.swap_first h42) (Seeds.swap_last h82) h14)
    (fun h83 => t2935 ctx m h0 h7 h14 h28 h42 h65 h83 h120 h140 h161)

theorem t2937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => Seeds.five2 (r728 m) h15 (Seeds.swap_first h42) h31 h129)
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => ctx.cL138 (r1236 m) h140 (Seeds.swap_last h15) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h0) h28)

theorem t2938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h83 : W83 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2937 ctx m h0 h7 h15 h28 h31 h42 h120 h140 h161)
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => ctx.cL235 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h15) (Seeds.swap_last h33) (Seeds.swap_first h7))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t2939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five13 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h7) (Seeds.swap_last h15))
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.six25 m h15 h140 h42 h82 h7 h120)
    (fun h83 => t2938 ctx m h0 h7 h15 h28 h42 h65 h83 h120 h140 h161)

theorem t2940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h42 : W42 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h140 : W140 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => Seeds.six4 (r1020 m) h120 (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h17)) h66 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h42) h7)
    (fun h67 => ctx.cL20 (r3204 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_first h79) (Seeds.swap_first h67))
    (fun h68 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit92 (r3545 m) (Seeds.swap_first h79) (Seeds.swap_last h17) (Seeds.swap_last h69) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.five17 (r794 m) (Seeds.swap_last (Seeds.swap_first h42)) h140 (Seeds.swap_last h79) (Seeds.swap_first h71) (Seeds.swap_first h65))

theorem t2941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h83 : W83 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL19 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h120) (Seeds.swap_last h28))
    (fun h97 => Seeds.six21 (r3248 m) (Seeds.swap_first h181) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h120)) h42 h17 (Seeds.swap_first h97) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h98 => ctx.cL140 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h83) (Seeds.swap_first h17) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2942 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2940 ctx m h0 h7 h17 h42 h65 h79 h120 h140 h181)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t2941 ctx m h0 h7 h17 h28 h42 h65 h83 h120 h140 h161 h181)

theorem t2943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2936 ctx m h0 h7 h14 h28 h42 h65 h120 h140 h161 h181)
    (fun h15 => t2939 ctx m h0 h7 h15 h28 h42 h65 h120 h140 h161 h181)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t2942 ctx m h0 h7 h17 h28 h42 h65 h120 h140 h161 h181)

theorem t2944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => ctx.cL70 (r4158 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h65))
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => Seeds.six37 (r746 m) h131 h28 h120 h7 h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h161))

theorem t2945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => t2944 ctx m h0 h7 h28 h33 h65 h82 h98 h120 h140 h161)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL197 (r4118 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h120))

theorem t2946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL302 (r1994 m) (Seeds.swap_last h82) (Seeds.swap_last h181) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t2945 ctx m h0 h7 h28 h43 h65 h82 h98 h120 h140 h161 h181)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2528 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => t2946 ctx m h0 h7 h28 h43 h65 h82 h120 h140 h161 h181)
    (fun h83 => Seeds.unit61 (r662 m) h83 (Seeds.swap_last h7) h43 (Seeds.swap_last h140) (Seeds.swap_first h120))

theorem t2948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => t2943 ctx m h0 h7 h28 h42 h65 h120 h140 h161 h181)
    (fun h43 => t2947 ctx m h0 h7 h28 h43 h65 h120 h140 h161 h181)
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t2949 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h31 : W31 m) (h65 : W65 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit59 (r956 m) (Seeds.swap_last h97) h120 (Seeds.swap_first h161) (Seeds.swap_first h0) h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five35 (r4142 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2949 ctx m h0 h7 h15 h31 h65 h120 h142 h161)
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => Seeds.six50 (r438 m) (Seeds.swap_first h65) h161 h33 (Seeds.swap_last (Seeds.swap_first h142)) h0 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h79) (Seeds.swap_first h28))
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL246 m h0 h7 h28 h35 h44 h65)

theorem t2951 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h83 : W83 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL235 (r3180 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h128))
    (fun h129 => Seeds.unit6 (r1706 m) h129 (Seeds.swap_first h15) (Seeds.swap_first h33))
    (fun h130 => Seeds.five2 (r1104 m) (Seeds.swap_last h120) h28 h161 h130)
    (fun h131 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t2952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => t2951 ctx m h7 h15 h28 h33 h65 h83 h120 h142 h161 h181)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => ctx.cL246 m h0 h7 h28 h35 h44 h65)

theorem t2953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h83 : W83 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => t2952 ctx m h0 h7 h15 h28 h44 h65 h83 h96 h120 h142 h161 h181)
    (fun h97 => Seeds.unit59 (r956 m) (Seeds.swap_last h97) h120 (Seeds.swap_first h161) (Seeds.swap_first h0) h142)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2950 ctx m h0 h7 h15 h28 h44 h65 h79 h120 h142 h161)
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => t2953 ctx m h0 h7 h15 h28 h44 h65 h83 h120 h142 h161 h181)

theorem t2955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => t2954 ctx m h0 h7 h15 h28 h44 h65 h120 h142 h161 h181)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t2956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h142 : W142 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => t2955 ctx m h0 h7 h15 h28 h65 h120 h142 h161 h181)
    (fun h16 => ctx.cL140 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_first h161) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem t2957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h161 : W161 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t2933 ctx m h0 h7 h28 h65 h120 h139 h161 h181)
    (fun h140 => t2948 ctx m h0 h7 h28 h65 h120 h140 h161 h181)
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => t2956 ctx m h0 h7 h28 h65 h120 h142 h161 h181)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h79 : W79 m) (h120 : W120 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL8 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) h140 h184)
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => ctx.cL157 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t2959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h65 : W65 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL302 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) h161 (Seeds.swap_first h31) h184)
    (fun h32 => ctx.cL8 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h120) h161 h32)
    (fun h33 => Seeds.six35 (r2670 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h28) h120)
    (fun h34 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit6 (r1752 m) (Seeds.swap_last h129) h17 h35)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L237 ctx, L294 ctx, L77 ctx, L240 ctx, t2926 ctx, t2957 ctx, t2958 ctx, t2959 ctx⟩

end SevenDirections.Checked.B36
