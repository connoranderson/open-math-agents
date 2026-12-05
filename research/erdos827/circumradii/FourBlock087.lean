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

/-! Conditional deductions for the seven-point chord proof, block 88. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B87

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL302 : ∀ m : Model G, W0 m → W7 m → W16 m → W64 m → W100 m → W125 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL236 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W99 m → W182 m → False
  cL294 : ∀ m : Model G, W0 m → W7 m → W28 m → W46 m → W80 m → W99 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL123 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W43 m → W83 m → W138 m → False
  cL46 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W35 m → W98 m → W126 m → False
  cL92 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W66 m → W83 m → W98 m → False
  cL188 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W66 m → W121 m → W131 m → False
  cL267 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W80 m → W126 m → False
  cL279 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W98 m → W125 m → False
  cL275 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W125 m → W143 m → False
  cL129 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W67 m → W130 m → False
  cL166 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W70 m → W127 m → False
  cL250 : ∀ m : Model G, W0 m → W7 m → W29 m → W42 m → W80 m → W124 m → W143 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL451 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W138 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL347 : ∀ m : Model G, W0 m → W7 m → W34 m → W99 m → W130 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL331 : ∀ m : Model G, W0 m → W7 m → W100 m → W138 m → W157 m → False
  cL448 : ∀ m : Model G, W0 m → W8 m → W16 m → W29 m → W98 m → False
  cL406 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W100 m → W125 m → False
  cL539 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W79 m → False
  cL568 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W140 m → False
  cL346 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W125 m → False
  cL380 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W122 m → W129 m → False
  cL501 : ∀ m : Model G, W0 m → W7 m → W14 m → W46 m → W139 m → W181 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL455 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W131 m → W161 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  cL464 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W44 m → W184 m → False
  cL321 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W69 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL714 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W61 m → W160 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL492 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W64 m → W160 m → False
  cL519 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W83 m → W126 m → False
  cL525 : ∀ m : Model G, W0 m → W7 m → W16 m → W121 m → W141 m → W183 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL498 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W64 m → W131 m → False
  cL426 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W47 m → W141 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL359 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → W160 m → False
  cL350 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W128 m → W180 m → False
  cL708 : ∀ m : Model G, W0 m → W7 m → W26 m → W70 m → W100 m → W121 m → False
  cL335 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W138 m → W158 m → False
  cL479 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W120 m → W181 m → False
  cL575 : ∀ m : Model G, W0 m → W7 m → W32 m → W80 m → W131 m → W183 m → False
  cL510 : ∀ m : Model G, W0 m → W7 m → W34 m → W98 m → W124 m → W156 m → False
  cL607 : ∀ m : Model G, W0 m → W7 m → W121 m → W143 m → W160 m → W180 m → False
  cL514 : ∀ m : Model G, W0 m → W7 m → W125 m → W129 m → W139 m → W160 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL667 : ∀ m : Model G, W0 m → W8 m → W29 m → W66 m → W123 m → W182 m → False
  cL429 : ∀ m : Model G, W0 m → W8 m → W32 m → W47 m → W121 m → W142 m → False
  cL709 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W42 m → W101 m → W130 m → False
  cL436 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W33 m → W42 m → W157 m → False
  cL649 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W63 m → W70 m → W120 m → False
  ct6859 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W43 m → W66 m → W130 m → False
  ct6860 : ∀ m : Model G, W0 m → W7 m → W27 m → W35 m → W43 m → W82 m → W101 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL595 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W43 m → W130 m → False
  cL362 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W81 m → W122 m → False
  cL419 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W42 m → W70 m → W98 m → False
  cL634 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W71 m → W96 m → W129 m → False
  cL355 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W71 m → W124 m → W180 m → False
  cL521 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W46 m → W139 m → False
  cL435 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W71 m → W121 m → False
  cL389 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W31 m → W71 m → W127 m → False
  cL611 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W71 m → W126 m → False
  cL520 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W97 m → W139 m → False
  cL437 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W98 m → W140 m → False
  cL410 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W66 m → W184 m → False
  cL456 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W71 m → W97 m → False
  cL557 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W71 m → W183 m → False

theorem t6861 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h101 : W101 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h82 => ctx.ct6860 m h0 h7 h27 h35 h43 h82 h101)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h67 : W67 m) (h130 : W130 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL318 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h35) (Seeds.swap_last h14) (Seeds.swap_first h27) (Seeds.swap_last h7))
    (fun h99 => Seeds.unit59 (r468 m) (Seeds.swap_last h130) h43 h35 (Seeds.swap_last h7) (Seeds.swap_first h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t6861 ctx m h0 h7 h14 h27 h35 h43 h101)

theorem t6863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h130 : W130 m) : False :=
  branch11 m
    (fun h66 => ctx.ct6859 m h0 h7 h14 h27 h35 h43 h66 h130)
    (fun h67 => t6862 ctx m h0 h7 h14 h27 h35 h43 h67 h130)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL68 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h43))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h43 : W43 m) (h130 : W130 m) : False :=
  t6863 ctx m h0 h7 h14 h27 h35 h43 h130

theorem t6864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h81 : W81 m) (h122 : W122 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => ctx.cL455 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h62 (Seeds.swap_last h14) h27 (Seeds.swap_first h35))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => ctx.cL20 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h0))

theorem L362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h81 : W81 m) (h122 : W122 m) : False :=
  t6864 ctx m h0 h7 h14 h27 h35 h81 h122

theorem t6865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h70 : W70 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL20 (r480 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h70 : W70 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => t6865 ctx m h0 h7 h14 h31 h70 h120)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit60 (r625 m) h70 h124 (Seeds.swap_first h161))
    (fun h125 => ctx.cL302 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t6867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t6866 ctx m h0 h7 h14 h27 h31 h70 h139 h161)
    (fun h140 => Seeds.six5 m h140 h42 h70 h98 h14 h7)
    (fun h141 => ctx.cL492 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_first h70) h14 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6868 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL279 (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_first h70) (Seeds.swap_last h42) (Seeds.swap_first h27) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL20 (r86 m) (Seeds.swap_last h42) h31 (Seeds.swap_first h159))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t6867 ctx m h0 h7 h14 h27 h31 h42 h70 h98 h161)

theorem t6869 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) (h129 : W129 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL708 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_first h35) (Seeds.swap_last h141) (Seeds.swap_last h157) h0)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL213 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_first h35) h27 (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => ctx.cL20 (r3398 m) h161 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h129)))

theorem t6870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => ctx.cL448 (r782 m) (Seeds.swap_first h42) h27 h7 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h126))
    (fun h127 => ctx.cL242 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t6869 ctx m h0 h14 h27 h35 h42 h70 h98 h129 h141)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL47 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h139) (Seeds.swap_first h27))
    (fun h140 => Seeds.six5 m h140 h42 h70 h98 h14 h7)
    (fun h141 => t6870 ctx m h0 h7 h14 h27 h35 h42 h70 h98 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6868 ctx m h0 h7 h14 h27 h31 h42 h70 h98)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t6871 ctx m h0 h7 h14 h27 h35 h42 h70 h98)

theorem L419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h70 : W70 m) (h98 : W98 m) : False :=
  t6872 ctx m h0 h7 h14 h27 h42 h70 h98

theorem t6873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h120 : W120 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL607 (r2688 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h139) (Seeds.swap_last h43) (Seeds.swap_first h7))
    (fun h140 => Seeds.six66 (r806 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h120) (Seeds.swap_first h129) (Seeds.swap_last h140) h14 h34 (Seeds.swap_first h71))
    (fun h141 => ctx.cL347 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h14 h141 h71)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h43 : W43 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => t6873 ctx m h0 h7 h14 h27 h34 h43 h71 h120 h129)
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cL331 (r2246 m) (Seeds.swap_last (Seeds.swap_first h96)) h71 (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last h14) (Seeds.swap_last h7))
    (fun h123 => ctx.cL20 (r2328 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h123) h7)
    (fun h124 => Seeds.unit74 (r1410 m) (Seeds.swap_first h124) h129 h161 (Seeds.swap_first h71))
    (fun h125 => ctx.cL346 m h0 h7 h14 h34 h71 h125)

theorem t6875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit66 (r1623 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h27) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h14)))
    (fun h43 => t6874 ctx m h0 h7 h14 h27 h34 h43 h71 h96 h129 h161)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL123 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h45 h161 h96)
    (fun h46 => Seeds.unit60 (r2101 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t6876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => ctx.cL539 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h34 h7 h14 h157)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL203 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h34) h159 (Seeds.swap_first h129) (Seeds.swap_first h96))
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => t6875 ctx m h0 h7 h14 h27 h34 h71 h96 h129 h161)

theorem t6877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t6876 ctx m h0 h7 h14 h27 h34 h71 h96 h129)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) : False :=
  t6877 ctx m h0 h7 h14 h27 h71 h96 h129

theorem t6878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL460 (r126 m) h7 h0 h61 h71 h27 (Seeds.swap_first h126))
    (fun h127 => Seeds.six25 (r966 m) (Seeds.swap_first h31) h71 h127 h14 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h71 : W71 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => ctx.cL286 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) (Seeds.swap_first h126) h180)
    (fun h127 => ctx.cL511 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0) h65 (Seeds.swap_last h124))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h71 : W71 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6878 ctx m h0 h7 h14 h27 h31 h61 h71 h180)
    (fun h62 => ctx.cK55 (r126 m) h7 h0 h62 h27 h124)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t6879 ctx m h0 h7 h14 h27 h31 h65 h71 h124 h180)

theorem t6881 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h71 : W71 m) (h124 : W124 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6880 ctx m h0 h7 h14 h27 h31 h71 h124 h180)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => Seeds.five34 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last h71) h34)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem L355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h71 : W71 m) (h124 : W124 m) (h180 : W180 m) : False :=
  t6881 ctx m h0 h7 h14 h27 h71 h124 h180

theorem t6882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h81 : W81 m) (h97 : W97 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL649 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h28 h46 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL335 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h0) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => ctx.cL525 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) h7 h28 h124)
    (fun h125 => Seeds.six17 (r312 m) (Seeds.swap_last h0) h125 h97 (Seeds.swap_first h46) (Seeds.swap_last h139) h160 h28)

theorem t6883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h81 : W81 m) (h97 : W97 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6882 ctx m h0 h7 h14 h28 h31 h46 h61 h81 h97 h139 h160)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit80 (r1727 m) h139 (Seeds.swap_last (Seeds.swap_first h14)) h160 (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL103 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h160)))

theorem t6884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h81 : W81 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t6883 ctx m h0 h7 h14 h28 h31 h46 h81 h97 h139 h160)
    (fun h98 => ctx.cL514 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last h98) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h99 => Seeds.unit72 (r4222 m) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h0) (Seeds.swap_first h28) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h100 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t6885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h81 : W81 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL591 (r26 m) (Seeds.swap_last h0) h31 h28 h14 (Seeds.swap_last h156) h139)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL329 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h46) (Seeds.swap_first h31))
    (fun h160 => t6884 ctx m h0 h7 h14 h28 h31 h46 h81 h139 h160)
    (fun h161 => ctx.cL617 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_last h81) (Seeds.swap_first h161) h28)

theorem t6886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h83 : W83 m) (h97 : W97 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL335 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 (Seeds.swap_last h61) (Seeds.swap_first h180) (Seeds.swap_last h14) (Seeds.swap_last h0))
    (fun h181 => ctx.cL501 m h0 h7 h14 h46 h139 h181)
    (fun h182 => ctx.cL138 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_first h83) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => ctx.cL709 (r3440 m) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h184 => ctx.cL12 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t6887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h65 : W65 m) (h83 : W83 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch21 m
    (fun h126 => ctx.cL321 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_first h83) (Seeds.swap_last h139) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r669 m) h65 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL479 (r3794 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last h31) (Seeds.swap_first h130) h28 (Seeds.swap_first h65))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h97 : W97 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6886 ctx m h0 h7 h14 h31 h46 h61 h83 h97 h139 h161)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL359 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h83) (Seeds.swap_last h139) h7 h63)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6887 ctx m h0 h7 h14 h28 h31 h46 h65 h83 h139 h161)

theorem t6889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t6888 ctx m h0 h7 h14 h28 h31 h46 h83 h97 h139 h161)
    (fun h98 => Seeds.six72 (r3794 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h98)) h28 (Seeds.swap_last h139) (Seeds.swap_first h83))
    (fun h99 => ctx.cL396 (r4116 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => ctx.cL20 (r1088 m) h28 (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t6890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h83 : W83 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL591 (r26 m) (Seeds.swap_last h0) h31 h28 h14 (Seeds.swap_last h156) h139)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL329 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h46) (Seeds.swap_first h31))
    (fun h160 => ctx.cL267 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_first h83) (Seeds.swap_last h139) (Seeds.swap_first h160) h0)
    (fun h161 => t6889 ctx m h0 h7 h14 h28 h31 h46 h83 h139 h161)

theorem t6891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit52 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6885 ctx m h0 h7 h14 h28 h31 h46 h81 h139)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => t6890 ctx m h0 h7 h14 h28 h31 h46 h83 h139)

theorem L521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h46 : W46 m) (h139 : W139 m) : False :=
  t6891 ctx m h0 h7 h14 h28 h31 h46 h139

theorem t6892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h83 : W83 m) (h121 : W121 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL380 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_first h7) h181 (Seeds.swap_last h71))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL464 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h28))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h98 : W98 m) (h121 : W121 m) : False :=
  branch30 m
    (fun h180 => ctx.cL331 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h83) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h181 => t6892 ctx m h0 h7 h14 h28 h31 h71 h83 h121 h181)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => ctx.cL165 (r1128 m) (Seeds.swap_last h28) (Seeds.swap_last h121) h7 (Seeds.swap_first h183) h71)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit6 (r3434 m) (Seeds.swap_last h185) (Seeds.swap_first h65) (Seeds.swap_first h71))

theorem t6894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h71 : W71 m) (h83 : W83 m) (h121 : W121 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL267 (r26 m) (Seeds.swap_last h0) h31 h28 h14 h71 h97 h121)
    (fun h98 => t6893 ctx m h0 h7 h14 h28 h31 h65 h71 h83 h98 h121)
    (fun h99 => ctx.cL300 (r2232 m) (Seeds.swap_last (Seeds.swap_first h31)) h71 h99 (Seeds.swap_last h0) h14 h7)
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => ctx.cL519 (r26 m) (Seeds.swap_last h0) h31 h28 h65 (Seeds.swap_first h101) h121)

theorem t6895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h71 : W71 m) (h121 : W121 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five2 (r552 m) (Seeds.swap_last h79) h14 (Seeds.swap_first h71) (Seeds.swap_first h65))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h82 => ctx.cL14 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h83 => t6894 ctx m h0 h7 h14 h28 h31 h65 h71 h83 h121)

theorem t6896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h121 : W121 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL321 (r26 m) (Seeds.swap_last h0) h31 h28 h14 h71 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6895 ctx m h0 h7 h14 h28 h31 h65 h71 h121)

theorem L435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h121 : W121 m) : False :=
  t6896 ctx m h0 h7 h14 h28 h31 h71 h121

theorem t6897 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h65 : W65 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five2 (r552 m) (Seeds.swap_last h79) h14 (Seeds.swap_first h71) (Seeds.swap_first h65))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))
    (fun h82 => ctx.cL11 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h83 => ctx.cL350 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0) (Seeds.swap_first h83) h7)

theorem t6898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six25 (r966 m) (Seeds.swap_first h31) h71 h127 h14 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL321 (r26 m) (Seeds.swap_last h0) h31 h28 h14 h71 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6897 ctx m h0 h7 h14 h31 h65 h71 h127)

theorem L389 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h71 : W71 m) (h127 : W127 m) : False :=
  t6898 ctx m h0 h7 h14 h28 h31 h71 h127

theorem t6899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL139 (r126 m) h7 h0 h61 h28 h34 (Seeds.swap_first h126))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL690 (r2408 m) (Seeds.swap_first h63) (Seeds.swap_last h71) (Seeds.swap_last h0) (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h14))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.five0 (r3420 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem L611 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h71 : W71 m) (h126 : W126 m) : False :=
  t6899 ctx m h0 h7 h14 h28 h34 h71 h126

theorem t6900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h61 : W61 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL51 (r126 m) h7 h0 (Seeds.swap_last h14) h61 h82 h28 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.six14 (r3326 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h97) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => ctx.cL359 (r84 m) (Seeds.swap_last h42) h14 h7 (Seeds.swap_first h82) (Seeds.swap_last h139) (Seeds.swap_first h125))

theorem t6901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch11 m
    (fun h66 => ctx.cL542 (r252 m) h31 (Seeds.swap_last h0) h66 h97 h65 (Seeds.swap_first h82))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => ctx.cL510 (r2942 m) (Seeds.swap_first h97) (Seeds.swap_first h65) h42 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h69) (Seeds.swap_last h14))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r3854 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t6902 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6901 ctx m h0 h14 h31 h42 h65 h82 h97 h139)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h34 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))

theorem t6903 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h82 : W82 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6900 ctx m h0 h7 h14 h28 h42 h61 h82 h97 h139)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => ctx.cL160 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h97) h63 h28)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t6902 ctx m h0 h7 h14 h28 h42 h65 h82 h97 h139)

theorem t6904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h97 : W97 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.six4 (r3326 m) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h42))
    (fun h82 => t6903 ctx m h0 h7 h14 h28 h42 h82 h97 h139)
    (fun h83 => Seeds.six52 (r3410 m) (Seeds.swap_last (Seeds.swap_first h14)) h42 (Seeds.swap_first h28) h0 (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h97)))

theorem L520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h97 : W97 m) (h139 : W139 m) : False :=
  t6904 ctx m h0 h7 h14 h28 h42 h97 h139

theorem t6905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h83 : W83 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => ctx.cL436 (r84 m) (Seeds.swap_last h42) h14 h31 h7 h28 h0 (Seeds.swap_last h120))
    (fun h121 => Seeds.unit6 (r2672 m) h160 (Seeds.swap_first h121) (Seeds.swap_first h140))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL329 m h0 h7 h28 h123)
    (fun h124 => Seeds.six6 (r3254 m) h42 (Seeds.swap_first h126) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h140)))
    (fun h125 => ctx.cL166 (r1238 m) h140 (Seeds.swap_last h126) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h125) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t6906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h98 : W98 m) (h126 : W126 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six5 (r566 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h14) (Seeds.swap_first h28) (Seeds.swap_last h0) (Seeds.swap_last h42) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL129 (r782 m) (Seeds.swap_first h42) h28 h7 h31 (Seeds.swap_first h160) (Seeds.swap_last h140) (Seeds.swap_first h81))
    (fun h82 => Seeds.six25 (r1208 m) (Seeds.swap_first h14) (Seeds.swap_first h82) (Seeds.swap_last h140) h7 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h98))
    (fun h83 => t6905 ctx m h0 h7 h14 h28 h31 h42 h83 h126 h140 h160)

theorem t6907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t6906 ctx m h0 h7 h14 h28 h31 h42 h98 h126 h140 h160)
    (fun h127 => ctx.cL704 (r2678 m) h160 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h98) (Seeds.swap_last h28) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL12 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h98) (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => ctx.cL14 (r1278 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h159) h31)
    (fun h160 => t6907 ctx m h0 h7 h14 h28 h31 h42 h98 h140 h160)
    (fun h161 => Seeds.six52 (r4160 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h140)))

theorem t6909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => ctx.cL46 m h0 h7 h14 h28 h35 h98 h126)
    (fun h127 => Seeds.six4 (r1110 m) (Seeds.swap_last h140) h127 (Seeds.swap_last h35) (Seeds.swap_last h98) (Seeds.swap_first h42) (Seeds.swap_first h0) h14)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL160 (r3050 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h159) (Seeds.swap_last h140) (Seeds.swap_first h129) h14)
    (fun h130 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch26 m
    (fun h156 => ctx.cL12 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h98) (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => t6909 ctx m h0 h7 h14 h28 h35 h42 h98 h140 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.six52 (r4160 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last (Seeds.swap_first h140)))

theorem t6911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t6908 ctx m h0 h7 h14 h28 h31 h42 h98 h140)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L520 ctx (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 (Seeds.swap_last (Seeds.swap_first h42)) h140 h98)
    (fun h34 => ctx.cL12 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h98) h28)
    (fun h35 => t6910 ctx m h0 h7 h14 h28 h35 h42 h98 h140)

theorem L437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h42 : W42 m) (h98 : W98 m) (h140 : W140 m) : False :=
  t6911 ctx m h0 h7 h14 h28 h42 h98 h140

theorem t6912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h127 : W127 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL61 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h31) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL164 (r26 m) (Seeds.swap_last h0) h31 h14 h66 h127 h139)
    (fun h140 => Seeds.unit6 (r1046 m) (Seeds.swap_last h127) (Seeds.swap_last h140) (Seeds.swap_last h184))
    (fun h141 => ctx.cL667 (r2702 m) h184 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => t6912 ctx m h0 h7 h14 h31 h63 h66 h127 h157 h184)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t6914 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => ctx.cL575 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h14) (Seeds.swap_last h184) (Seeds.swap_first h127))
    (fun h63 => t6913 ctx m h0 h7 h14 h29 h31 h63 h66 h98 h127 h184)
    (fun h64 => ctx.cL404 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h64 h29 (Seeds.swap_first h127))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6915 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h130 : W130 m) (h156 : W156 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL6 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL294 (r4022 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => L437 ctx (r540 m) h98 (Seeds.swap_last h31) (Seeds.swap_last h66) (Seeds.swap_first h46) h14 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h47 => Seeds.five2 (r534 m) (Seeds.swap_last h31) (Seeds.swap_last h14) (Seeds.swap_first h47) h29)

theorem t6916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h130 : W130 m) (h157 : W157 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL429 (r1592 m) (Seeds.swap_first h120) h130 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h14)) h157 (Seeds.swap_first h31))
    (fun h121 => Seeds.six33 m h14 h121 h7 h184 h98 h130 h0)
    (fun h122 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL164 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h31) (Seeds.swap_last h130) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6917 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => t6915 ctx m h7 h14 h29 h31 h66 h98 h130 h156 h184)
    (fun h157 => t6916 ctx m h0 h7 h14 h29 h31 h66 h98 h130 h157 h184)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h161 => ctx.cL164 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) h0 (Seeds.swap_first h130) (Seeds.swap_first h161))

theorem t6918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h98 : W98 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t6914 ctx m h0 h7 h14 h29 h31 h66 h98 h127 h184)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t6917 ctx m h0 h7 h14 h29 h31 h66 h98 h130 h184)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h66 : W66 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL61 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 (Seeds.swap_last h31) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => ctx.cL451 (r4044 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h140)) h29)
    (fun h141 => ctx.cL282 (r168 m) (Seeds.swap_last h7) h62 (Seeds.swap_last h14) h101 h141 h184)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL406 (r198 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h79 h0 h29 (Seeds.swap_first h127))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => ctx.cL597 (r4154 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h0))
    (fun h82 => ctx.cL20 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t6921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t6920 ctx m h0 h7 h14 h29 h63 h66 h101 h127 h184)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL568 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h31 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h62 => t6919 ctx m h0 h7 h14 h29 h31 h62 h66 h101 h184)
    (fun h63 => t6921 ctx m h0 h7 h14 h29 h31 h63 h66 h101 h184)
    (fun h64 => ctx.cL20 (r1478 m) (Seeds.swap_first h66) h64 (Seeds.swap_first h101))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => ctx.cL342 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h97) (Seeds.swap_first h184))
    (fun h98 => t6918 ctx m h0 h7 h14 h29 h31 h66 h98 h184)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => t6922 ctx m h0 h7 h14 h29 h31 h66 h101 h184)

theorem L410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h66 : W66 m) (h184 : W184 m) : False :=
  t6923 ctx m h0 h7 h14 h29 h31 h66 h184

theorem t6924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h42 : W42 m) (h63 : W63 m) (h71 : W71 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL690 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h71) (Seeds.swap_last h81) (Seeds.swap_last h97) (Seeds.swap_last h139) h63)
    (fun h140 => Seeds.unit107 (r1416 m) (Seeds.swap_first h71) (Seeds.swap_last h97) (Seeds.swap_first h0) h140 (Seeds.swap_last h29))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t6925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL92 (r482 m) h14 (Seeds.swap_last h42) (Seeds.swap_last h31) h81 h0 (Seeds.swap_first h29) h61)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => t6924 ctx m h0 h7 h14 h29 h42 h63 h71 h81 h97)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h81 : W81 m) (h97 : W97 m) : False :=
  branch7 m
    (fun h42 => t6925 ctx m h0 h7 h14 h29 h31 h42 h71 h81 h97)
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL143 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h46 h71 h81)
    (fun h47 => Seeds.five2 (r534 m) (Seeds.swap_last h31) (Seeds.swap_last h14) (Seeds.swap_first h47) h29)

theorem t6927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h97 : W97 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r889 m) h31 h180 (Seeds.swap_last h82) h14)
    (fun h181 => ctx.cL342 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_first h97) (Seeds.swap_first h181) h71)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL188 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h97 (Seeds.swap_last h0) h183 (Seeds.swap_last h7) h82)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => ctx.cL714 (r252 m) h31 (Seeds.swap_last h0) h29 h71 h14 (Seeds.swap_last (Seeds.swap_first h185)))

theorem t6928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h97 : W97 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6927 ctx m h0 h7 h14 h29 h31 h61 h71 h82 h97)
    (fun h62 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h63 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => ctx.cL539 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h82 h31)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6926 ctx m h0 h7 h14 h29 h31 h71 h81 h97)
    (fun h82 => t6928 ctx m h0 h7 h14 h29 h31 h71 h82 h97)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem L456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h97 : W97 m) : False :=
  t6929 ctx m h0 h7 h14 h29 h31 h71 h97

theorem t6930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h42 : W42 m) (h71 : W71 m) (h81 : W81 m) (h183 : W183 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit111 (r1404 m) (Seeds.swap_first h42) h14 (Seeds.swap_first h81) h126 (Seeds.swap_last (Seeds.swap_first h29)) h71)
    (fun h127 => ctx.cL498 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h183) (Seeds.swap_last h0) (Seeds.swap_last h81))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.six49 (r3038 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h81)) h130 (Seeds.swap_first h42))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h81 : W81 m) (h183 : W183 m) : False :=
  branch7 m
    (fun h42 => t6930 ctx m h0 h7 h14 h29 h31 h42 h71 h81 h183)
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL329 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL143 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) h46 h71 h81)
    (fun h47 => Seeds.five2 (r534 m) (Seeds.swap_last h31) (Seeds.swap_last h14) (Seeds.swap_first h47) h29)

theorem t6932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => ctx.cL426 (r126 m) h7 h0 h61 h82 h71 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL275 (r252 m) h31 (Seeds.swap_last h0) h29 h71 h14 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h124))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t6933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL250 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) h120 h183 h71 (Seeds.swap_last h7) (Seeds.swap_last h82))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t6932 ctx m h0 h7 h14 h29 h31 h61 h71 h82 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t6934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h82 : W82 m) (h183 : W183 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t6933 ctx m h0 h7 h14 h29 h31 h61 h71 h82 h183)
    (fun h62 => ctx.cL236 (r26 m) (Seeds.swap_last h0) h31 h14 (Seeds.swap_last h62) h82 h183)
    (fun h63 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => ctx.cL539 (r126 m) h7 h0 (Seeds.swap_last h14) h64 h82 h31)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t6935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL20 (r2690 m) (Seeds.swap_last h71) (Seeds.swap_last h183) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t6931 ctx m h0 h7 h14 h29 h31 h71 h81 h183)
    (fun h82 => t6934 ctx m h0 h7 h14 h29 h31 h71 h82 h183)
    (fun h83 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem L557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h71 : W71 m) (h183 : W183 m) : False :=
  t6935 ctx m h0 h7 h14 h29 h31 h71 h183

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L595 ctx, L362 ctx, L419 ctx, L634 ctx, L355 ctx, L521 ctx, L435 ctx, L389 ctx, L611 ctx, L520 ctx, L437 ctx, L410 ctx, L456 ctx, L557 ctx⟩

end SevenDirections.Checked.B87
