import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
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
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 36. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B35

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL195 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W181 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL113 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W123 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL234 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W142 m → False
  cL78 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W96 m → W122 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL161 : ∀ m : Model G, W0 m → W7 m → W25 m → W46 m → W80 m → W138 m → False
  cL157 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W161 m → W184 m → False
  cL225 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W63 m → W80 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL31 : ∀ m : Model G, W0 m → W7 m → W27 m → W44 m → W124 m → W126 m → False
  cL244 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W67 m → W185 m → False
  cL107 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W69 m → W185 m → False
  ct2800 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W81 m → W124 m → W126 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL182 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W80 m → W185 m → False
  cL184 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W82 m → W185 m → False
  cL289 : ∀ m : Model G, W0 m → W7 m → W27 m → W83 m → W140 m → W183 m → False
  cL75 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W46 m → W123 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL212 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W70 m → W123 m → False
  cL91 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W79 m → W123 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  ct2875 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W44 m → W79 m → W142 m → W158 m → W185 m → False
  ct2879 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W44 m → W79 m → W158 m → W185 m → False
  ct2880 : ∀ m : Model G, W0 m → W16 m → W28 m → W33 m → W44 m → W79 m → W126 m → W142 m → W158 m → W185 m → False

theorem t2801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.ct2800 m h0 h7 h14 h27 h65 h81 h124 h126)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t2802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2801 ctx m h0 h7 h14 h27 h65 h70 h124 h126 h139)
    (fun h140 => Seeds.unit60 (r602 m) h27 h140 h184)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t2803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => ctx.cL286 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) (Seeds.swap_first h126) h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2802 ctx m h0 h7 h14 h27 h65 h70 h124 h126 h184)
    (fun h185 => ctx.cL243 m h0 h7 h27 h70 h185)

theorem t2804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL31 m h0 h7 h27 h44 h124 h126)
    (fun h45 => Seeds.unit66 (r505 m) h27 (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h143)) h45)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))

theorem t2805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h79 : W79 m) (h124 : W124 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h143 => t2804 ctx m h0 h7 h16 h27 h65 h79 h124 h126 h143 h184)

theorem t2806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2805 ctx m h0 h7 h16 h27 h65 h79 h124 h126 h184)
    (fun h80 => ctx.cL20 (r2570 m) (Seeds.swap_last h65) (Seeds.swap_last h184) (Seeds.swap_last h80))
    (fun h81 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))

theorem t2807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit6 (r1838 m) h124 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => ctx.cL165 (r126 m) h7 h0 (Seeds.swap_first h65) (Seeds.swap_first h126) (Seeds.swap_last h158))
    (fun h159 => t2806 ctx m h0 h7 h16 h27 h65 h70 h124 h126 h159 h184)
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL8 (r876 m) h126 (Seeds.swap_first h0) h124 (Seeds.swap_first h161))

theorem t2808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch30 m
    (fun h180 => ctx.cL298 (r1764 m) (Seeds.swap_last h180) (Seeds.swap_last h70) (Seeds.swap_first h126) (Seeds.swap_last h65) h0 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2807 ctx m h0 h7 h16 h27 h65 h70 h124 h126 h184)
    (fun h185 => ctx.cL243 m h0 h7 h27 h70 h185)

theorem t2809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h124 : W124 m) (h126 : W126 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2803 ctx m h0 h7 h14 h27 h65 h70 h124 h126)
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t2808 ctx m h0 h7 h16 h27 h65 h70 h124 h126)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t2810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h126 : W126 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2809 ctx m h0 h7 h27 h65 h70 h124 h126)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem L65 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h70 : W70 m) (h126 : W126 m) : False :=
  t2810 ctx m h0 h7 h27 h65 h70 h126

theorem t2811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL121 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h158 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h159 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => Seeds.six78 (r1878 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h47) h185 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h141) (Seeds.swap_first h32) (Seeds.swap_last h27) h96 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h32 : W32 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.six59 (r1616 m) (Seeds.swap_first h80) (Seeds.swap_first h66) h141 (Seeds.swap_last h27) h185 (Seeds.swap_first h32) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h16 => t2811 ctx m h0 h7 h16 h27 h32 h47 h65 h66 h80 h96 h120 h141 h185)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t2813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t2812 ctx m h0 h7 h27 h32 h47 h65 h66 h80 h96 h120 h141 h185)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL47 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) (Seeds.swap_first h141) h65)
    (fun h35 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r974 m) h27 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit59 (r340 m) h141 (Seeds.swap_last h96) h45 h66 (Seeds.swap_first h27))
    (fun h46 => ctx.cL20 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_first h27) (Seeds.swap_first h46))
    (fun h47 => t2813 ctx m h0 h7 h27 h47 h65 h66 h80 h96 h120 h141 h185)

theorem t2815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL134 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h27) h185)
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => t2814 ctx m h0 h7 h27 h65 h66 h80 h96 h120 h141 h185)
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit80 (r3403 m) (Seeds.swap_last h27) (Seeds.swap_last h7) (Seeds.swap_first h32) (Seeds.swap_first h65) h138 (Seeds.swap_last h185))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL281 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h124 h80)
    (fun h35 => ctx.cL41 (r1518 m) (Seeds.swap_last (Seeds.swap_first h66)) h17 h80 h0 (Seeds.swap_last h65) (Seeds.swap_first h35))

theorem t2817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit80 (r3378 m) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h16) (Seeds.swap_first h124) h96 h185)
    (fun h17 => t2816 ctx m h0 h7 h17 h27 h65 h66 h80 h96 h124 h138 h185)

theorem t2818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t2817 ctx m h0 h7 h27 h65 h66 h80 h96 h124 h138 h185)
    (fun h139 => ctx.cL232 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) h185 (Seeds.swap_last h27) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit60 (r2774 m) (Seeds.swap_last h0) (Seeds.swap_last h80) (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t2815 ctx m h0 h7 h27 h65 h66 h80 h96 h120 h185)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2818 ctx m h0 h7 h27 h65 h66 h80 h96 h124 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h27 : W27 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL29 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h32 => ctx.cL138 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h17))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit6 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h157 : W157 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit72 (r1393 m) h7 h185 (Seeds.swap_last h80) (Seeds.swap_last h157) h15)
    (fun h16 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => t2820 ctx m h0 h17 h27 h65 h80 h100 h157 h185)

theorem t2822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h80 : W80 m) (h100 : W100 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => t2821 ctx m h0 h7 h27 h65 h80 h100 h157 h185)
    (fun h158 => Seeds.unit6 (r1250 m) h158 h27 (Seeds.swap_first h100))
    (fun h159 => Seeds.unit100 (r1318 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h80 : W80 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t2819 ctx m h0 h7 h27 h65 h66 h80 h96 h185)
    (fun h97 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t2822 ctx m h0 h7 h27 h65 h80 h100 h185)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h80 : W80 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2823 ctx m h0 h7 h27 h65 h66 h80 h185)
    (fun h67 => ctx.cL244 m h0 h7 h27 h65 h67 h185)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL107 m h0 h7 h27 h65 h69 h185)
    (fun h70 => ctx.cL243 m h0 h7 h27 h70 h185)
    (fun h71 => ctx.cL20 (r3638 m) (Seeds.swap_first h80) (Seeds.swap_first h71) (Seeds.swap_first h65))

theorem L182 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h80 : W80 m) (h185 : W185 m) : False :=
  t2824 ctx m h0 h7 h27 h65 h80 h185

theorem t2825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h66 : W66 m) (h82 : W82 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL134 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h27) h185)
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.six24 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h82 : W82 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit80 (r3378 m) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h16) (Seeds.swap_first h124) h96 h185)
    (fun h97 => ctx.cL232 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h98 => Seeds.six24 (r966 m) h27 h98 (Seeds.swap_first h31) h82 h7 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five5 (r750 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 h100 h82)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h65 : W65 m) (h82 : W82 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2826 ctx m h0 h7 h16 h27 h31 h65 h82 h124 h185)
    (fun h32 => Seeds.unit80 (r3403 m) (Seeds.swap_last h27) (Seeds.swap_last h7) (Seeds.swap_first h32) (Seeds.swap_first h65) h138 (Seeds.swap_last h185))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t2828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h82 : W82 m) (h124 : W124 m) (h138 : W138 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit100 (r2979 m) (Seeds.swap_last h27) h14 (Seeds.swap_first h159) (Seeds.swap_last h185) (Seeds.swap_last h0))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t2827 ctx m h0 h7 h16 h27 h65 h82 h124 h138 h185)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t2829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.five40 (r1974 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h185) h82 (Seeds.swap_first h0) (Seeds.swap_last h157))
    (fun h158 => L182 ctx (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h124 h158 (Seeds.swap_last h185))
    (fun h159 => t2828 ctx m h0 h7 h27 h65 h82 h124 h138 h159 h185)
    (fun h160 => Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h124 : W124 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => t2829 ctx m h0 h7 h27 h65 h66 h82 h124 h138 h185)
    (fun h139 => ctx.cL232 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) h185 (Seeds.swap_last h27) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit66 (r2713 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h82)) h66)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h66 : W66 m) (h82 : W82 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t2825 ctx m h0 h7 h27 h66 h82 h120 h185)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2830 ctx m h0 h7 h27 h65 h66 h82 h124 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h82 : W82 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2831 ctx m h0 h7 h27 h65 h66 h82 h185)
    (fun h67 => ctx.cL244 m h0 h7 h27 h65 h67 h185)
    (fun h68 => ctx.cL20 (r3290 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h185) (Seeds.swap_last h68))
    (fun h69 => ctx.cL107 m h0 h7 h27 h65 h69 h185)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL14 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem L184 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h82 : W82 m) (h185 : W185 m) : False :=
  t2832 ctx m h0 h7 h27 h65 h82 h185

theorem t2833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL157 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h7) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h127 => Seeds.five2 (r4104 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => ctx.cL139 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h130 => Seeds.unit80 (r2178 m) (Seeds.swap_last h122) (Seeds.swap_last h130) h7 h183 (Seeds.swap_last h34) (Seeds.swap_first h96))
    (fun h131 => ctx.cL161 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last h140) h183)

theorem t2834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h62 : W62 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h140 : W140 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit66 (r1117 m) (Seeds.swap_first h32) (Seeds.swap_first h62) (Seeds.swap_first h183) (Seeds.swap_first h160))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t2833 ctx m h0 h7 h27 h34 h62 h83 h96 h122 h140 h160 h183)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t2835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h62 : W62 m) (h69 : W69 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => ctx.cL157 (r920 m) (Seeds.swap_last h126) h140 h122 (Seeds.swap_first h7) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h127 => Seeds.five2 (r4104 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => ctx.cK54 (r3800 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h161) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h183)) h122)
    (fun h131 => ctx.cL161 (r1008 m) (Seeds.swap_last h27) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h0)) h131 (Seeds.swap_last h140) h183)

theorem t2836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h34 : W34 m) (h62 : W62 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.six19 (r242 m) h140 h183 h66 h7 (Seeds.swap_first h27) (Seeds.swap_first h83))
    (fun h67 => ctx.cL8 (r4128 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2835 ctx m h0 h7 h27 h62 h69 h83 h96 h122 h140 h161 h183)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit6 (r2594 m) (Seeds.swap_last h183) h71 h83)

theorem t2837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h62 : W62 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit60 (r2040 m) h62 h32 h161)
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t2836 ctx m h0 h7 h27 h34 h62 h83 h96 h122 h140 h161 h183)
    (fun h35 => Seeds.six11 (r1110 m) (Seeds.swap_first h183) (Seeds.swap_last h83) (Seeds.swap_last h35) h122 (Seeds.swap_last h140) h161)

theorem t2838 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h62 : W62 m) (h83 : W83 m) (h96 : W96 m) (h122 : W122 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => t2834 ctx m h0 h7 h27 h62 h83 h96 h122 h140 h160 h183)
    (fun h161 => t2837 ctx m h0 h7 h27 h62 h83 h96 h122 h140 h161 h183)

theorem t2839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h62 : W62 m) (h83 : W83 m) (h96 : W96 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => t2838 ctx m h0 h7 h27 h62 h83 h96 h122 h140 h183)
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit66 (r1039 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h183) h124)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t2840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h83 : W83 m) (h96 : W96 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => t2839 ctx m h0 h7 h27 h62 h83 h96 h140 h183)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.five13 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t2841 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h124 : W124 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.six11 (r2216 m) (Seeds.swap_last h7) h42 (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h27) (Seeds.swap_last h0))
    (fun h127 => Seeds.five2 (r4104 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1262 m) (Seeds.swap_last h128) (Seeds.swap_last h140))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit100 (r2396 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_first h61) h140)
    (fun h131 => Seeds.unit74 (r1399 m) h161 (Seeds.swap_first h131) (Seeds.swap_first h124) h69)

theorem t2842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h97 : W97 m) (h124 : W124 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => ctx.cL70 (r4128 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h69) (Seeds.swap_first h124))
    (fun h161 => t2841 ctx m h0 h7 h27 h42 h61 h69 h83 h124 h140 h161 h183)

theorem t2843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h124 : W124 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.six19 (r242 m) h140 h183 h66 h7 (Seeds.swap_first h27) (Seeds.swap_first h83))
    (fun h67 => ctx.cL8 (r4128 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2842 ctx m h0 h7 h27 h42 h61 h69 h83 h97 h124 h140 h183)
    (fun h70 => Seeds.five21 (r1232 m) h140 h124 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h71 => Seeds.unit6 (r2594 m) (Seeds.swap_last h183) h71 h83)

theorem t2844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h42 : W42 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => Seeds.six25 (r1574 m) (Seeds.swap_first h0) h27 (Seeds.swap_last (Seeds.swap_first h120)) h61 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2843 ctx m h0 h7 h27 h42 h61 h83 h97 h124 h140 h183)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t2845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h124 : W124 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch11 m
    (fun h66 => Seeds.six19 (r242 m) h140 h183 h66 h7 (Seeds.swap_first h27) (Seeds.swap_first h83))
    (fun h67 => ctx.cL8 (r4128 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL276 (r3368 m) h83 (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h61) (Seeds.swap_last h69))
    (fun h70 => Seeds.five21 (r1232 m) h140 h124 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h71 => Seeds.unit6 (r2594 m) (Seeds.swap_last h183) h71 h83)

theorem t2846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h140 : W140 m) (h161 : W161 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL281 (r3440 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h120) (Seeds.swap_first h14))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => t2845 ctx m h0 h7 h27 h45 h61 h83 h97 h124 h140 h183)
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t2847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t2846 ctx m h0 h7 h14 h27 h45 h61 h83 h97 h140 h161 h183)

theorem t2848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h45 : W45 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2847 ctx m h0 h7 h14 h27 h45 h61 h83 h97 h140 h183)
    (fun h15 => ctx.cK55 (r1236 m) h140 (Seeds.swap_last h15) (Seeds.swap_last h45) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => ctx.cL121 (r126 m) h7 h0 h17 h61 h27 h140)

theorem t2849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => t2844 ctx m h0 h7 h27 h42 h61 h83 h97 h140 h183)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h45 => t2848 ctx m h0 h7 h27 h45 h61 h83 h97 h140 h183)
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h83 : W83 m) (h97 : W97 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2849 ctx m h0 h7 h27 h61 h83 h97 h140 h183)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.five13 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h65 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))

theorem t2851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h83 : W83 m) (h140 : W140 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => t2840 ctx m h0 h7 h27 h83 h96 h140 h183)
    (fun h97 => t2850 ctx m h0 h7 h27 h83 h97 h140 h183)
    (fun h98 => ctx.cL143 (r2604 m) (Seeds.swap_last h183) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h99 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem L289 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h83 : W83 m) (h140 : W140 m) (h183 : W183 m) : False :=
  t2851 ctx m h0 h7 h27 h83 h140 h183

theorem t2852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => ctx.cL78 (r126 m) h7 h0 h17 h28 h97 h123)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => ctx.cL6 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28 h7)

theorem t2853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2852 ctx m h0 h7 h17 h28 h32 h46 h65 h123)

theorem t2854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL74 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) h123 h46 h28)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t2853 ctx m h0 h7 h17 h28 h32 h46 h123)

theorem L75 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h46 : W46 m) (h123 : W123 m) : False :=
  t2854 ctx m h0 h7 h28 h32 h46 h123

theorem t2855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h71 : W71 m) (h97 : W97 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.six6 (r3326 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h81 => ctx.cL14 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h47) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t2856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h63 : W63 m) (h71 : W71 m) : False :=
  branch16 m
    (fun h96 => Seeds.six6 (r2600 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h97 => t2855 ctx m h0 h7 h15 h28 h32 h47 h63 h71 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => ctx.cL6 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28 h7)

theorem t2857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL225 (r126 m) h7 h0 h61 h71 h28 h32)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t2856 ctx m h0 h7 h15 h28 h32 h47 h63 h71)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit60 (r1399 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t2858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t2857 ctx m h0 h7 h15 h28 h32 h47 h71)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L114 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h71 : W71 m) : False :=
  t2858 ctx m h0 h7 h28 h32 h47 h71

theorem t2859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL291 (r918 m) (Seeds.swap_last h126) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_first h32) (Seeds.swap_last h70) (Seeds.swap_last h65))
    (fun h127 => ctx.cL234 (r2318 m) (Seeds.swap_first h127) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h28) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => ctx.cL247 (r126 m) h7 h0 h70 h123 (Seeds.swap_last h131))

theorem t2860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2859 ctx m h0 h7 h16 h28 h32 h65 h70 h123)

theorem t2861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h123 : W123 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => ctx.cL113 m h0 h7 h15 h28 h70 h123)
    (fun h16 => t2860 ctx m h0 h7 h16 h28 h32 h70 h123)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L212 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h70 : W70 m) (h123 : W123 m) : False :=
  t2861 ctx m h0 h7 h28 h32 h70 h123

theorem t2862 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL234 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h100) (Seeds.swap_first h28) (Seeds.swap_last h123))
    (fun h101 => ctx.cL6 (r3650 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_first h101) h28 h7)

theorem t2863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2862 ctx m h7 h28 h32 h65 h79 h123)

theorem L91 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h79 : W79 m) (h123 : W123 m) : False :=
  t2863 ctx m h0 h7 h28 h32 h79 h123

theorem t2864 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit100 (r3115 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h65) h16)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t2865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h124 : W124 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => ctx.cL66 (r126 m) h7 h0 (Seeds.swap_first h65) h142 (Seeds.swap_first h126))
    (fun h127 => t2864 ctx m h16 h28 h35 h44 h65 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => ctx.cL139 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t2866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h142 : W142 m) : False :=
  branch20 m
    (fun h120 => ctx.cL29 m h0 h7 h16 h81 h120 h142)
    (fun h121 => ctx.cL165 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h81)) h0 (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL44 m h0 h7 h28 h44 h123)
    (fun h124 => t2865 ctx m h0 h7 h16 h28 h35 h44 h65 h124 h142)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL152 (r126 m) h7 h0 (Seeds.swap_first h65) h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t2866 ctx m h0 h7 h16 h28 h35 h44 h65 h81 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => t2867 ctx m h0 h7 h16 h28 h35 h44 h65 h81)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t2869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t2868 ctx m h0 h7 h28 h35 h44 h65 h81)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem L246 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) : False :=
  t2869 ctx m h0 h7 h28 h35 h44 h65

theorem t2870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch20 m
    (fun h120 => ctx.cL195 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h67) h7 (Seeds.swap_last h120))
    (fun h121 => ctx.cL179 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h67 h121 (Seeds.swap_last h44))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL44 m h0 h7 h28 h44 h123)
    (fun h124 => ctx.cL82 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h67) (Seeds.swap_last h16))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => Seeds.unit60 (r2803 m) (Seeds.swap_last h28) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => t2870 ctx m h0 h7 h16 h28 h44 h65 h67 h81)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem t2872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => t2871 ctx m h0 h7 h28 h44 h65 h67 h81)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))

theorem L209 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) : False :=
  t2872 ctx m h0 h7 h28 h44 h65 h67

theorem t2873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h121 : W121 m) (h131 : W131 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL244 (r722 m) (Seeds.swap_first h0) h15 h31 h131 h121 (Seeds.swap_first h185))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => Seeds.unit66 (r507 m) h28 (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => ctx.cL278 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h121)))

theorem t2874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => ctx.cL219 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h129) (Seeds.swap_first h185) (Seeds.swap_first h0) (Seeds.swap_first h44))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t2873 ctx m h0 h15 h28 h44 h79 h121 h131 h142 h158 h185)

theorem t2875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h121 => t2874 ctx m h0 h7 h15 h28 h44 h79 h121 h142 h158 h185)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL44 m h0 h7 h28 h44 h123)
    (fun h124 => ctx.cL29 (r4142 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => ctx.cL165 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) h15 (Seeds.swap_first h185) (Seeds.swap_first h125))

theorem t2876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h44 : W44 m) (h99 : W99 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL236 (r126 m) h7 h0 h61 h44 (Seeds.swap_first h99) (Seeds.swap_last h158))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t2877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h65 : W65 m) (h100 : W100 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h121 => Seeds.six1 (r768 m) h185 h100 h28 h16 (Seeds.swap_last h121) (Seeds.swap_last h158))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL44 m h0 h7 h28 h44 h123)
    (fun h124 => Seeds.five7 (r4082 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h44 : W44 m) (h79 : W79 m) (h100 : W100 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six74 (r918 m) (Seeds.swap_first h61) (Seeds.swap_first h100) h158 (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_first h185) (Seeds.swap_last h28))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL17 (r4164 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2877 ctx m h0 h7 h16 h28 h44 h65 h100 h158 h185)

theorem t2879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => t2876 ctx m h0 h7 h28 h44 h99 h158)
    (fun h100 => t2878 ctx m h0 h7 h16 h28 h44 h79 h100 h158 h185)
    (fun h101 => Seeds.unit6 (r1274 m) (Seeds.swap_last h158) h28 (Seeds.swap_first h101))

theorem t2880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h79 : W79 m) (h126 : W126 m) (h142 : W142 m) (h158 : W158 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL47 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h142 h66)
    (fun h67 => ctx.cL20 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => ctx.cL6 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69) (Seeds.swap_first h185))
    (fun h70 => Seeds.six5 (r846 m) h70 h126 h44 (Seeds.swap_last h158) (Seeds.swap_last h16) (Seeds.swap_first h0))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L65 ctx, L182 ctx, L184 ctx, L289 ctx, L75 ctx, L114 ctx, L212 ctx, L91 ctx, L246 ctx, L209 ctx, t2875 ctx, t2879 ctx, t2880 ctx⟩

end SevenDirections.Checked.B35
