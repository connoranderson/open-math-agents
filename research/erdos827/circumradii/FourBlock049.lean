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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 50. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B49

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL2 : ∀ m : Model G, W0 m → W7 m → W25 m → W80 m → W124 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL102 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W83 m → W126 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL158 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W96 m → W157 m → False
  cL127 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W182 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL147 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W129 m → W185 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL265 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W158 m → W185 m → False
  cL173 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W98 m → W125 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL125 : ∀ m : Model G, W0 m → W7 m → W26 m → W126 m → W142 m → W157 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL223 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W100 m → W123 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  cL306 : ∀ m : Model G, W0 m → W7 m → W28 m → W126 m → W161 m → W180 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL233 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W120 m → W183 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL80 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W63 m → W184 m → False
  cL297 : ∀ m : Model G, W0 m → W8 m → W17 m → W71 m → W121 m → W141 m → False
  cL283 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W46 m → W121 m → W139 m → False
  cL26 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W126 m → W185 m → False
  cL249 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W46 m → W130 m → W139 m → False
  cL110 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W68 m → W129 m → W139 m → False
  cL269 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W42 m → W161 m → False
  ct3886 : ∀ m : Model G, W7 m → W16 m → W26 m → W32 m → W42 m → W65 m → False
  ct3889 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W45 m → W65 m → W120 m → W141 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL264 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W65 m → W120 m → False
  cL172 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W61 m → W120 m → False
  cL267 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W80 m → W126 m → False
  cL279 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W98 m → W125 m → False
  cL168 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W70 m → W126 m → False
  cL241 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W65 m → W79 m → W141 m → False
  cL268 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W83 m → W125 m → W126 m → False
  cL144 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W42 m → W83 m → W131 m → False
  ct3964 : ∀ m : Model G, W0 m → W7 m → W27 m → W45 m → W65 m → W79 m → W120 m → W142 m → False
  ct3966 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W45 m → W65 m → W79 m → W120 m → W143 m → W158 m → False

theorem t3890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.ct3889 m h0 h7 h16 h26 h32 h45 h65 h120 h141)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t3891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h120 : W120 m) : False :=
  branch7 m
    (fun h42 => ctx.ct3886 m h7 h16 h26 h32 h42 h65)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => t3890 ctx m h0 h7 h16 h26 h32 h45 h65 h120)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem L264 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h120 : W120 m) : False :=
  t3891 ctx m h0 h7 h16 h26 h32 h65 h120

theorem t3892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL6 (r200 m) (Seeds.swap_last h66) h79 h183 (Seeds.swap_first h120))
    (fun h80 => ctx.cL20 (r2580 m) h183 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL294 (r1718 m) h129 (Seeds.swap_first h120) h183 (Seeds.swap_first h61) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r158 m) (Seeds.swap_first h120) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42) h0 h61)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t3892 ctx m h0 h7 h26 h44 h61 h66 h120 h129 h183)
    (fun h45 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.six19 (r1848 m) (Seeds.swap_first h33) h47 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h66) (Seeds.swap_first h183) (Seeds.swap_last h16))

theorem t3894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h120 : W120 m) (h129 : W129 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cL32 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h157) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h158 => ctx.cL164 m h0 h7 h26 h61 h120 h158)
    (fun h159 => ctx.cL247 (r1718 m) h129 (Seeds.swap_first h120) (Seeds.swap_first h61) h159 (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL102 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 (Seeds.swap_first h161) h61)

theorem t3895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => ctx.cL164 (r126 m) h7 h0 h61 h26 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h182))
    (fun h183 => t3893 ctx m h0 h7 h16 h26 h33 h61 h66 h120 h129 h183)
    (fun h184 => t3894 ctx m h0 h7 h16 h26 h33 h61 h120 h129 h184)
    (fun h185 => ctx.cL143 (r974 m) h33 h26 h120 h66 (Seeds.swap_last (Seeds.swap_first h185)))

theorem t3896 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit66 (r751 m) (Seeds.swap_first h141) h66 h98 (Seeds.swap_last h47))
    (fun h99 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit72 (r2125 m) (Seeds.swap_first h61) h47 (Seeds.swap_last h100) (Seeds.swap_last h141) (Seeds.swap_first h66))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t3897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL233 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_last h120) (Seeds.swap_first h26) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t3896 ctx m h0 h7 h26 h47 h61 h66 h120 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t3898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r158 m) (Seeds.swap_first h120) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42) h0 h61)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.cL24 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h33) (Seeds.swap_last h45) h120)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t3897 ctx m h0 h7 h16 h26 h47 h61 h66 h120 h130)

theorem t3899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL242 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) h101 (Seeds.swap_last h66) h33)
    (fun h80 => Seeds.unit60 (r1383 m) h131 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t3900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h100 => Seeds.six26 (r852 m) (Seeds.swap_first h7) h120 (Seeds.swap_first h0) h44 (Seeds.swap_first h100) h61)
    (fun h101 => t3899 ctx m h0 h7 h26 h33 h44 h61 h66 h101 h120 h131)

theorem t3901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL233 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_last h120) (Seeds.swap_first h26) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t3896 ctx m h0 h7 h26 h47 h61 h66 h120 h141)
    (fun h142 => Seeds.five2 (r2964 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL160 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) h131 h120 (Seeds.swap_first h143) h7)

theorem t3902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r158 m) (Seeds.swap_first h120) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42) h0 h61)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t3900 ctx m h0 h7 h26 h33 h44 h61 h66 h120 h131)
    (fun h45 => ctx.cL235 m h0 h7 h16 h33 h45 h131)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t3901 ctx m h0 h7 h16 h26 h33 h47 h61 h66 h120 h131)

theorem t3903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h66 : W66 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t3895 ctx m h0 h7 h16 h26 h33 h61 h66 h120 h129)
    (fun h130 => t3898 ctx m h0 h7 h16 h26 h33 h61 h66 h120 h130)
    (fun h131 => t3902 ctx m h0 h7 h16 h26 h33 h61 h66 h120 h131)

theorem t3904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h61 : W61 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h79) (Seeds.swap_last h183))
    (fun h80 => ctx.cL20 (r2580 m) h183 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL294 (r1718 m) h129 (Seeds.swap_first h120) h183 (Seeds.swap_first h61) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t3905 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h120 : W120 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit59 (r1659 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h120)) h61 h142 (Seeds.swap_first h0))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h70 : W70 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL158 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h33) (Seeds.swap_last h70))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL298 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h185 (Seeds.swap_first h61) (Seeds.swap_first h0))
    (fun h142 => t3905 ctx m h0 h7 h26 h61 h120 h142 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h70 : W70 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h182 => ctx.cL164 (r126 m) h7 h0 h61 h26 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h182))
    (fun h183 => t3904 ctx m h0 h7 h33 h61 h70 h120 h129 h183)
    (fun h184 => ctx.cL195 (r4020 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h185 => t3906 ctx m h0 h7 h16 h26 h33 h61 h70 h120 h185)

theorem t3908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t3907 ctx m h0 h7 h16 h26 h33 h61 h70 h120 h129)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.five13 (r1500 m) (Seeds.swap_last (Seeds.swap_first h7)) h70 h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t3909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h120 : W120 m) : False :=
  branch11 m
    (fun h66 => t3903 ctx m h0 h7 h16 h26 h33 h61 h66 h120)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h70 => t3908 ctx m h0 h7 h16 h26 h33 h61 h70 h120)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem L172 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h120 : W120 m) : False :=
  t3909 ctx m h0 h7 h16 h26 h33 h61 h120

theorem t3910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h67 : W67 m) (h80 : W80 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL138 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h99 (Seeds.swap_last h0) (Seeds.swap_last h42) h7)
    (fun h33 => ctx.cL49 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h33 h7 (Seeds.swap_last h126) (Seeds.swap_last h80))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL214 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last h99) h126 (Seeds.swap_last h26) h7)

theorem t3911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h80 : W80 m) (h99 : W99 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t3910 ctx m h0 h7 h16 h26 h42 h67 h80 h99 h126)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL160 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_last h80) (Seeds.swap_first h69) h16)
    (fun h70 => Seeds.unit66 (r2215 m) (Seeds.swap_first h126) h42 (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h67 : W67 m) (h80 : W80 m) (h100 : W100 m) (h126 : W126 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.six64 (r86 m) h32 h16 (Seeds.swap_last h67) (Seeds.swap_first h100) (Seeds.swap_last h80) (Seeds.swap_last h42))
    (fun h33 => ctx.cL49 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h33 h7 (Seeds.swap_last h126) (Seeds.swap_last h80))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t3913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t3912 ctx m h0 h7 h16 h42 h67 h80 h100 h126)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL297 (r1694 m) h69 (Seeds.swap_last h64) h0 (Seeds.swap_last (Seeds.swap_first h16)) h100 (Seeds.swap_last h26))
    (fun h70 => Seeds.unit66 (r2215 m) (Seeds.swap_first h126) h42 (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => t3911 ctx m h0 h7 h16 h26 h42 h80 h99 h126)
    (fun h100 => t3913 ctx m h0 h7 h16 h26 h42 h64 h80 h100 h126)
    (fun h101 => Seeds.five37 (r3318 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h80)) h126)

theorem t3915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h67 : W67 m) (h80 : W80 m) (h100 : W100 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => ctx.cL243 (r992 m) h121 h126 h159 (Seeds.swap_first h7) (Seeds.swap_first h80))
    (fun h160 => ctx.cL80 (r3072 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h67))
    (fun h161 => Seeds.six57 (r3074 m) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h67) h16 (Seeds.swap_first h26) h161 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h7))

theorem t3916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h67 : W67 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit59 (r1661 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h126)) h67 h141 (Seeds.swap_first h0))
    (fun h100 => t3915 ctx m h0 h7 h16 h26 h45 h64 h67 h80 h100 h121 h126 h141)
    (fun h101 => ctx.cL127 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h67) (Seeds.swap_first h64) (Seeds.swap_last h0))

theorem t3917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.six31 (r780 m) (Seeds.swap_last h80) h26 (Seeds.swap_first h0) (Seeds.swap_first h141) h96 h69 h16)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL297 (r1694 m) h69 (Seeds.swap_last h64) h0 (Seeds.swap_last (Seeds.swap_first h16)) h100 (Seeds.swap_last h26))
    (fun h101 => ctx.cL20 (r1694 m) h69 (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t3918 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h70 : W70 m) (h80 : W80 m) (h101 : W101 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r301 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h180) (Seeds.swap_first h70))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL29 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h80 (Seeds.swap_first h183) h26 h101)
    (fun h184 => ctx.cL36 (r170 m) (Seeds.swap_last h7) h80 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.six17 (r1200 m) (Seeds.swap_last h126) (Seeds.swap_first h185) (Seeds.swap_last h45) h7 h64 (Seeds.swap_first h80) h141)

theorem t3919 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h70 : W70 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => ctx.cL152 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h121) h70 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL3 (r3254 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h70)))
    (fun h100 => ctx.cL11 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h101 => t3918 ctx m h7 h16 h26 h45 h64 h70 h80 h101 h121 h126 h141)

theorem t3920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t3916 ctx m h0 h7 h16 h26 h45 h64 h67 h80 h121 h126 h141)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t3917 ctx m h0 h16 h26 h64 h69 h80 h141)
    (fun h70 => t3919 ctx m h7 h16 h26 h45 h64 h70 h80 h121 h126 h141)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL306 (r26 m) (Seeds.swap_last h0) h31 h16 h121 (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL283 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_first h143) (Seeds.swap_first h7) h182 (Seeds.swap_last h64))
    (fun h183 => ctx.cL143 (r558 m) (Seeds.swap_last h80) (Seeds.swap_first h45) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h184 => ctx.cL36 (r170 m) (Seeds.swap_last h7) h80 h121 (Seeds.swap_first h184))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL265 (r992 m) h121 h126 h158 h143 (Seeds.swap_first h96) (Seeds.swap_first h80))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.six41 (r1764 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h45)) h0 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h64) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3921 ctx m h0 h7 h16 h31 h45 h64 h80 h121 h126 h143)
    (fun h32 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => ctx.cL242 (r1260 m) h158 (Seeds.swap_last h33) (Seeds.swap_last h126) (Seeds.swap_first h143) (Seeds.swap_last h121) h7)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t3922 ctx m h0 h7 h16 h26 h35 h45 h64 h80 h121 h126 h143 h158)

theorem t3924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => t3923 ctx m h0 h7 h16 h26 h45 h64 h80 h121 h126 h143 h158)
    (fun h159 => ctx.cL243 (r992 m) h121 h126 h159 (Seeds.swap_first h7) (Seeds.swap_first h80))
    (fun h160 => ctx.cL243 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h143) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t3920 ctx m h0 h7 h16 h26 h45 h64 h80 h121 h126 h141)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => t3924 ctx m h0 h7 h16 h26 h45 h64 h80 h121 h126 h143)

theorem t3926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL147 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h64) (Seeds.swap_last h121))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit72 (r616 m) h47 (Seeds.swap_last h126) (Seeds.swap_first h141) h0 (Seeds.swap_last h80))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t3927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => t3914 ctx m h0 h7 h16 h26 h42 h64 h80 h121 h126)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => t3925 ctx m h0 h7 h16 h26 h45 h64 h80 h121 h126)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t3926 ctx m h0 h7 h16 h47 h64 h80 h121 h126)

theorem t3928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch16 m
    (fun h96 => ctx.cL278 m h0 h7 h16 h26 h96 h125)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit6 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => ctx.cL302 m h0 h7 h16 h64 h100 h125)
    (fun h101 => Seeds.five37 (r3318 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h80)) h126)

theorem t3929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit107 (r610 m) h126 h125 (Seeds.swap_last h67) (Seeds.swap_last h42) h64)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t3928 ctx m h0 h7 h16 h26 h42 h64 h69 h80 h125 h126)
    (fun h70 => Seeds.unit66 (r2215 m) (Seeds.swap_first h126) h42 (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h70 : W70 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => ctx.cL278 m h0 h7 h16 h26 h96 h125)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL12 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h99) (Seeds.swap_last h70))
    (fun h100 => ctx.cL302 m h0 h7 h16 h64 h100 h125)
    (fun h101 => Seeds.six38 (r1764 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h141) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h126) (Seeds.swap_first h80) (Seeds.swap_last h125) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t3931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h70 : W70 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => t3930 ctx m h0 h7 h16 h26 h45 h64 h70 h80 h125 h126 h141 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t3932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.six35 (r986 m) h45 h125 (Seeds.swap_first h67) (Seeds.swap_last h64) h126 h141 (Seeds.swap_first h7))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.six11 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h141) (Seeds.swap_first h69) h26 (Seeds.swap_last h7) (Seeds.swap_first h64))
    (fun h70 => t3931 ctx m h0 h7 h16 h26 h45 h64 h70 h80 h125 h126 h141)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h45 : W45 m) (h64 : W64 m) (h125 : W125 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => Seeds.unit60 (r645 m) h64 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => ctx.cL41 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h143) (Seeds.swap_last h45) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h125))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h125 : W125 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3933 ctx m h0 h7 h31 h45 h64 h125 h126 h143)
    (fun h32 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit60 (r655 m) h35 (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t3935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t3932 ctx m h0 h7 h16 h26 h45 h64 h80 h125 h126 h141)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => t3934 ctx m h0 h7 h16 h26 h45 h64 h125 h126 h143)

theorem t3936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => t3929 ctx m h0 h7 h16 h26 h42 h64 h80 h125 h126)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => t3935 ctx m h0 h7 h16 h26 h45 h64 h80 h125 h126)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL312 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h80) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t3937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t3927 ctx m h0 h7 h16 h26 h64 h80 h121 h126)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t3936 ctx m h0 h7 h16 h26 h64 h80 h125 h126)

theorem L267 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h126 : W126 m) : False :=
  t3937 ctx m h0 h7 h16 h26 h64 h80 h126

theorem t3938 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r925 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h180) (Seeds.swap_first h125))
    (fun h67 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL173 m h0 h7 h26 h69 h98 h125)
    (fun h70 => Seeds.five2 (r434 m) (Seeds.swap_last h98) h26 (Seeds.swap_first h64) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h79 : W79 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => t3938 ctx m h0 h7 h16 h26 h64 h79 h98 h125 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t3940 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t3939 ctx m h0 h7 h16 h26 h64 h79 h98 h125)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL258 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h98) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL312 m h0 h7 h26 h83 h98 h125)

theorem L279 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h125 : W125 m) : False :=
  t3940 ctx m h0 h7 h16 h26 h64 h98 h125

theorem t3941 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit107 (r1431 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL52 (r878 m) h126 h121 h141 (Seeds.swap_first h26) (Seeds.swap_first h185) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70))

theorem t3942 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h121 : W121 m) (h126 : W126 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => ctx.cL98 (r126 m) h7 h0 (Seeds.swap_first h65) h70 h139 (Seeds.swap_first h126))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t3941 ctx m h7 h16 h26 h65 h70 h121 h126 h141 h185)
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3943 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h121 : W121 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => ctx.cL298 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_first h126) (Seeds.swap_last h65) h0 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t3942 ctx m h0 h7 h16 h26 h65 h70 h121 h126 h185)

theorem t3944 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t3943 ctx m h0 h7 h16 h26 h65 h70 h121 h126)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L168 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h126 : W126 m) : False :=
  t3944 ctx m h0 h7 h16 h26 h65 h70 h126

theorem t3945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => Seeds.six4 (r1638 m) h141 (Seeds.swap_last h180) (Seeds.swap_last h65) h26 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h66)) h79)
    (fun h67 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => Seeds.unit66 (r301 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h180) (Seeds.swap_first h70))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h141 : W141 m) (h159 : W159 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL138 m h0 h7 h16 h26 h79 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit72 (r4246 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six52 (r1982 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h26)) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h141))

theorem t3947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL2 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last h141) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.five37 (r4010 m) (Seeds.swap_first h182) (Seeds.swap_first h158) (Seeds.swap_last h79) (Seeds.swap_last h141) (Seeds.swap_last h0))
    (fun h159 => t3946 ctx m h0 h7 h16 h26 h65 h66 h79 h141 h159 h182)
    (fun h160 => ctx.cL11 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h161 => ctx.cL20 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t3948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t3947 ctx m h0 h7 h16 h26 h65 h66 h79 h121 h129 h141 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL126 (r126 m) h7 h0 (Seeds.swap_first h65) h121 (Seeds.swap_last h131) (Seeds.swap_last h182))

theorem t3949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => ctx.cL20 (r1982 m) h182 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.five37 (r4010 m) (Seeds.swap_first h182) (Seeds.swap_first h158) (Seeds.swap_last h79) (Seeds.swap_last h141) (Seeds.swap_last h0))
    (fun h159 => Seeds.unit60 (r628 m) h69 h141 h159)
    (fun h160 => ctx.cL73 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t3950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h121 : W121 m) (h126 : W126 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => ctx.cL138 m h0 h7 h16 h26 h79 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit80 (r452 m) (Seeds.swap_first h16) h69 (Seeds.swap_last (Seeds.swap_first h141)) h0 (Seeds.swap_first h100) h26)
    (fun h101 => t3949 ctx m h0 h69 h79 h101 h121 h126 h141 h182)

theorem t3951 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => t3950 ctx m h0 h7 h16 h26 h65 h69 h79 h121 h126 h141 h182)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL126 (r126 m) h7 h0 (Seeds.swap_first h65) h121 (Seeds.swap_last h131) (Seeds.swap_last h182))

theorem t3952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t3948 ctx m h0 h7 h16 h26 h65 h66 h79 h121 h141 h182)
    (fun h67 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t3951 ctx m h0 h7 h16 h26 h65 h69 h79 h121 h141 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t3953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h79 : W79 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL52 (r878 m) h126 h121 h141 (Seeds.swap_first h26) (Seeds.swap_first h185) (Seeds.swap_last h100))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.five2 (r1010 m) h157 h33 (Seeds.swap_first h129) (Seeds.swap_first h141))
    (fun h130 => ctx.cL265 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h16 h130 h79 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h131 => ctx.cL121 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h16 h131 h65)

theorem t3954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h79 : W79 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => t3953 ctx m h0 h16 h26 h33 h65 h79 h100 h121 h141 h157 h185)
    (fun h158 => ctx.cL265 m h0 h7 h26 h65 h158 h185)
    (fun h159 => Seeds.unit72 (r4246 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h160 => ctx.cL184 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t3955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h100 : W100 m) (h121 : W121 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL26 (r26 m) (Seeds.swap_last h0) h31 h26 h7 h65 h121 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h32 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => t3954 ctx m h0 h7 h16 h26 h33 h65 h79 h100 h121 h141 h185)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL80 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) h121 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t3956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => ctx.cL138 m h0 h7 h16 h26 h79 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t3955 ctx m h0 h7 h16 h26 h65 h79 h100 h121 h141 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h121 : W121 m) (h141 : W141 m) : False :=
  branch30 m
    (fun h180 => t3945 ctx m h0 h7 h16 h26 h65 h79 h121 h141 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => t3952 ctx m h0 h7 h16 h26 h65 h79 h121 h141 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => t3956 ctx m h0 h7 h16 h26 h65 h79 h121 h141 h185)

theorem t3958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => t3957 ctx m h0 h7 h16 h26 h65 h79 h121 h141)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L241 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h141 : W141 m) : False :=
  t3958 ctx m h0 h7 h16 h26 h65 h79 h141

theorem t3959 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h125 : W125 m) (h126 : W126 m) (h142 : W142 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit74 (r3558 m) (Seeds.swap_first h180) (Seeds.swap_last h142) (Seeds.swap_first h156) h16)
    (fun h157 => ctx.cL125 m h0 h7 h26 h126 h142 h157)
    (fun h158 => Seeds.unit92 (r4301 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL36 (r2552 m) h125 (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3960 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h83 : W83 m) (h125 : W125 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => t3959 ctx m h0 h7 h16 h26 h44 h125 h126 h142 h180)
    (fun h181 => ctx.cL247 (r3182 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h126) (Seeds.swap_first h0))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t3961 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h44 : W44 m) (h83 : W83 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit6 (r1152 m) (Seeds.swap_last h139) h16 h83)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL234 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) h141 h125 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h142 => t3960 ctx m h0 h7 h16 h26 h44 h83 h125 h126 h142)
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t3962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h83 : W83 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch7 m
    (fun h42 => ctx.cL223 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_last h126) (Seeds.swap_first h125) (Seeds.swap_first h83))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t3961 ctx m h0 h7 h16 h26 h44 h83 h125 h126)
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L268 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h83 : W83 m) (h125 : W125 m) (h126 : W126 m) : False :=
  t3962 ctx m h0 h7 h16 h26 h83 h125 h126

theorem t3963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h83 : W83 m) (h131 : W131 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL269 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h16 (Seeds.swap_first h42) h83)
    (fun h32 => ctx.cL110 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h131) (Seeds.swap_first h83) h7 h27)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L144 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h42 : W42 m) (h83 : W83 m) (h131 : W131 m) : False :=
  t3963 ctx m h0 h7 h16 h27 h42 h83 h131

theorem t3964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h159 => ctx.cL160 m h0 h7 h45 h142 h159)
    (fun h160 => ctx.cL240 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h45) h27 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => ctx.cL261 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h45) (Seeds.swap_last h142) h161)

theorem t3965 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL216 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_last h27) h31 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h65))
    (fun h32 => ctx.cL249 (r2222 m) (Seeds.swap_first h96) h65 (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h45) (Seeds.swap_last h7))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => L267 ctx (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) h120 h7 h16 (Seeds.swap_first h96))

theorem t3966 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h45 : W45 m) (h65 : W65 m) (h79 : W79 m) (h120 : W120 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => t3965 ctx m h0 h7 h16 h27 h45 h65 h79 h96 h120 h158)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => ctx.cL103 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h45) (Seeds.swap_first h65) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h99 => Seeds.unit6 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h45) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.six72 (r3072 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h45)) h143 (Seeds.swap_last (Seeds.swap_first h79)) h16 (Seeds.swap_last h158) h101)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L264 ctx, L172 ctx, L267 ctx, L279 ctx, L168 ctx, L241 ctx, L268 ctx, L144 ctx, t3964 ctx, t3966 ctx⟩

end SevenDirections.Checked.B49
