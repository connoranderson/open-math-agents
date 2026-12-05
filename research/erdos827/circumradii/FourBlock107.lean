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
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 108. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B107

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL235 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W131 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL312 : ∀ m : Model G, W0 m → W7 m → W26 m → W83 m → W98 m → W125 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL282 : ∀ m : Model G, W0 m → W7 m → W32 m → W82 m → W126 m → W143 m → False
  cL73 : ∀ m : Model G, W0 m → W7 m → W33 m → W43 m → W125 m → W161 m → False
  cL288 : ∀ m : Model G, W0 m → W8 m → W14 m → W63 m → W71 m → W127 m → False
  cL141 : ∀ m : Model G, W0 m → W8 m → W17 m → W34 m → W63 m → W71 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL292 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W71 m → W127 m → W139 m → False
  cL200 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W46 m → W65 m → W120 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL506 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W142 m → False
  cL704 : ∀ m : Model G, W0 m → W7 m → W34 m → W69 m → W185 m → False
  cL404 : ∀ m : Model G, W0 m → W7 m → W34 m → W100 m → W125 m → False
  cL639 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W69 m → False
  cL680 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W79 m → W156 m → False
  cL638 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W100 m → W139 m → False
  cL565 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W43 m → W65 m → False
  cL415 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W35 m → W83 m → False
  cL414 : ∀ m : Model G, W0 m → W7 m → W15 m → W26 m → W67 m → W83 m → False
  cL396 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W79 m → W181 m → False
  cL318 : ∀ m : Model G, W0 m → W7 m → W15 m → W42 m → W70 m → W97 m → False
  cL648 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W63 m → W127 m → False
  cL591 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W138 m → W158 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL685 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W81 m → W121 m → False
  cL375 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W70 m → W126 m → False
  cL376 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W121 m → W142 m → False
  cL315 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W156 m → False
  cL700 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W83 m → W125 m → False
  cL460 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W64 m → W138 m → False
  cL511 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W68 m → W100 m → False
  cL401 : ∀ m : Model G, W0 m → W7 m → W26 m → W67 m → W125 m → W184 m → False
  cL641 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W125 m → W128 m → False
  cL344 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W161 m → W184 m → False
  cL599 : ∀ m : Model G, W0 m → W7 m → W32 m → W124 m → W127 m → W183 m → False
  cL445 : ∀ m : Model G, W0 m → W7 m → W35 m → W45 m → W120 m → W128 m → False
  cL607 : ∀ m : Model G, W0 m → W7 m → W121 m → W143 m → W160 m → W180 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL690 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W71 m → W141 m → False
  cL612 : ∀ m : Model G, W0 m → W8 m → W17 m → W46 m → W83 m → W129 m → False
  cL595 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W43 m → W130 m → False
  cL395 : ∀ m : Model G, W0 m → W7 m → W14 m → W34 m → W71 m → W127 m → W159 m → False
  cL496 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W64 m → W126 m → False
  cL705 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W47 m → W79 m → W121 m → False
  cL558 : ∀ m : Model G, W0 m → W7 m → W16 m → W61 m → W80 m → W125 m → W181 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL927 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W138 m → False
  cL823 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W128 m → False
  cL970 : ∀ m : Model G, W0 m → W7 m → W29 m → W82 m → W126 m → False
  cL900 : ∀ m : Model G, W0 m → W7 m → W34 m → W67 m → W185 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL853 : ∀ m : Model G, W0 m → W7 m → W99 m → W121 m → W130 m → False
  cL1025 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W126 m → W156 m → False
  cL889 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W140 m → W183 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL872 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W70 m → W100 m → False
  cL759 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W129 m → False
  cL721 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W126 m → False
  cL948 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W43 m → W64 m → False
  cL775 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W81 m → W123 m → False
  cL730 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W70 m → W131 m → False
  cL1018 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W96 m → W130 m → False
  ct8390 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W70 m → W131 m → W159 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL810 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W131 m → W159 m → False
  cL863 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W131 m → W143 m → False
  cL906 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W130 m → W185 m → False
  cL922 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W82 m → W141 m → False
  cL945 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W67 m → W120 m → False
  cL1001 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W44 m → W156 m → False
  cL916 : ∀ m : Model G, W0 m → W7 m → W26 m → W35 m → W83 m → W127 m → False
  cL953 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W100 m → W159 m → False
  cL808 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W81 m → W156 m → False
  cL732 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W100 m → W125 m → False
  cL1040 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W139 m → W183 m → False
  cL772 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W161 m → False
  cL1035 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W101 m → W156 m → False
  cL771 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W158 m → False
  cL1004 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W138 m → W158 m → False
  cL1006 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W142 m → W158 m → False
  cL888 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W80 m → False
  cL866 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W70 m → W181 m → False
  cL725 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W100 m → W125 m → False
  ct8460 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W61 m → W69 m → W98 m → W120 m → W130 m → W156 m → False
  ct8461 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W65 m → W69 m → W98 m → W120 m → W130 m → W156 m → False

theorem t8391 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h70 : W70 m) (h131 : W131 m) (h138 : W138 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL730 m h0 h7 h16 h43 h70 h131)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL404 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h159) (Seeds.swap_last h45) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL311 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h159) (Seeds.swap_first h47) h0)

theorem t8392 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h70 : W70 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => t8391 ctx m h0 h7 h16 h32 h70 h131 h138 h159)
    (fun h139 => ctx.cL258 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h139) (Seeds.swap_last h159) h0)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL20 (r2672 m) h131 (Seeds.swap_last h159) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit6 (r2606 m) (Seeds.swap_last h159) (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t8393 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h70 : W70 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct8390 m h0 h7 h16 h31 h70 h131 h159)
    (fun h32 => t8392 ctx m h0 h7 h16 h32 h70 h131 h159)
    (fun h33 => Seeds.five13 (r1500 m) (Seeds.swap_last (Seeds.swap_first h7)) h70 h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem L810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h70 : W70 m) (h131 : W131 m) (h159 : W159 m) : False :=
  t8393 ctx m h0 h7 h16 h70 h131 h159

theorem t8394 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h131 : W131 m) (h143 : W143 m) : False :=
  branch20 m
    (fun h120 => ctx.cL74 (r3912 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => ctx.cL8 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) h131 h143)
    (fun h122 => ctx.cL15 (r3032 m) (Seeds.swap_first h122) h143 h131 (Seeds.swap_first h0))
    (fun h123 => ctx.cL15 (r2432 m) (Seeds.swap_first h123) (Seeds.swap_last h131) (Seeds.swap_last h143) (Seeds.swap_first h7))
    (fun h124 => ctx.cL8 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_last h131))
    (fun h125 => ctx.cL213 m h0 h7 h16 h82 h125 h143)

theorem L863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h131 : W131 m) (h143 : W143 m) : False :=
  t8394 ctx m h0 h7 h16 h82 h131 h143

theorem t8395 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL599 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h185) (Seeds.swap_first h0) h123 (Seeds.swap_first h25))
    (fun h26 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h27 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h28 => ctx.cL329 m h0 h7 h28 h123)
    (fun h29 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))

theorem L906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  t8395 ctx m h0 h7 h16 h123 h130 h185

theorem t8396 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h99 : W99 m) (h123 : W123 m) (h141 : W141 m) (h184 : W184 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL637 (r3626 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h99)) h0)
    (fun h15 => Seeds.unit82 (r4695 m) h82 (Seeds.swap_first h15) (Seeds.swap_last h7) h47 (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last h0))
    (fun h16 => ctx.cL507 (r1838 m) h141 (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h184) (Seeds.swap_last h16) (Seeds.swap_last h47))
    (fun h17 => ctx.cL15 (r1448 m) (Seeds.swap_first h7) h17 h47 h25)

theorem t8397 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h99 : W99 m) (h141 : W141 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL806 (r24 m) (Seeds.swap_last h0) h25 h47 (Seeds.swap_last h122) h158)
    (fun h123 => t8396 ctx m h0 h7 h25 h47 h82 h99 h123 h141 h184)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t8398 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h62 : W62 m) (h82 : W82 m) (h99 : W99 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2528 m) h99 h183)
    (fun h184 => t8397 ctx m h0 h7 h25 h47 h82 h99 h141 h158 h184)
    (fun h185 => Seeds.five3 (r1838 m) h185 (Seeds.swap_first h62) (Seeds.swap_first h0) (Seeds.swap_last h158))

theorem t8399 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h99 : W99 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t8398 ctx m h0 h7 h25 h47 h62 h82 h99 h141 h158)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => ctx.cL376 (r2532 m) h99 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h0) h47 (Seeds.swap_last h7))
    (fun h65 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))

theorem t8400 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit107 (r615 m) (Seeds.swap_last h158) (Seeds.swap_first h141) h97 (Seeds.swap_last h0) (Seeds.swap_first h82))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => t8399 ctx m h0 h7 h25 h47 h82 h99 h141 h158)
    (fun h100 => Seeds.five0 (r1704 m) (Seeds.swap_first h7) h82 (Seeds.swap_first h25) h100)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t8401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => ctx.cL315 m h0 h7 h25 h47 h82 h156)
    (fun h157 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h158 => t8400 ctx m h0 h7 h25 h47 h82 h141 h158)
    (fun h159 => Seeds.five0 (r1766 m) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h160 => ctx.cL20 (r4106 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h25))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem L922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h82 : W82 m) (h141 : W141 m) : False :=
  t8401 ctx m h0 h7 h25 h47 h82 h141

theorem t8402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL638 (r2486 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h131) (Seeds.swap_first h67) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h181 => ctx.cL318 (r1574 m) (Seeds.swap_first h15) (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) h67 (Seeds.swap_last h181))
    (fun h182 => ctx.cL573 (r368 m) h26 h32 (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => ctx.cL506 (r3326 m) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t8403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h161 : W161 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => t8402 ctx m h0 h7 h15 h26 h32 h67 h100 h120 h131 h161)
    (fun h16 => ctx.cL119 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h26) h120)
    (fun h17 => ctx.cL690 (r870 m) h120 (Seeds.swap_first h0) h131 (Seeds.swap_last h17) h161 (Seeds.swap_first h67))

theorem t8404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) : False :=
  branch26 m
    (fun h156 => ctx.cL342 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL11 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_last h7) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t8403 ctx m h0 h7 h26 h32 h67 h100 h120 h131 h161)

theorem t8405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h100 : W100 m) (h120 : W120 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h129 => L863 ctx (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h67) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => t8404 ctx m h0 h7 h26 h32 h67 h100 h120 h131)

theorem t8406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h120 : W120 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.six39 (r4136 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => t8405 ctx m h0 h7 h26 h32 h67 h100 h120)
    (fun h101 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem L945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h67 : W67 m) (h120 : W120 m) : False :=
  t8406 ctx m h0 h7 h26 h32 h67 h120

theorem t8407 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => ctx.cL721 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last h156) h26 (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L1001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h156 : W156 m) : False :=
  t8407 ctx m h0 h7 h26 h34 h44 h156

theorem t8408 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h83 : W83 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL50 m h0 h7 h14 h26 h35 h63 h120)
    (fun h15 => ctx.cL415 m h0 h7 h15 h26 h35 h83)
    (fun h16 => ctx.cL648 m h0 h7 h16 h26 h63 h127)
    (fun h17 => ctx.cL329 (r2358 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t8409 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h83 : W83 m) (h96 : W96 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t8408 ctx m h0 h7 h26 h35 h63 h83 h120 h127)
    (fun h64 => ctx.cL395 (r872 m) h120 h127 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_first h26) (Seeds.swap_last h64) (Seeds.swap_last h83))
    (fun h65 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t8410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h83 : W83 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => t8409 ctx m h0 h7 h26 h35 h83 h96 h120 h127)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))
    (fun h99 => Seeds.five34 (r2678 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h99) h120 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h7))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t8411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h83 : W83 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t8410 ctx m h0 h7 h26 h35 h83 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL700 m h0 h7 h26 h35 h83 h125)

theorem L916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h83 : W83 m) (h127 : W127 m) : False :=
  t8411 ctx m h0 h7 h26 h35 h83 h127

theorem t8412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h83 : W83 m) (h100 : W100 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL591 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) h159 (Seeds.swap_last h131))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.five0 (r1946 m) (Seeds.swap_first h7) h63 (Seeds.swap_first h44) (Seeds.swap_first h100))
    (fun h64 => ctx.cL119 (r126 m) h7 h0 h64 h44 (Seeds.swap_first h159))
    (fun h65 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t8413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h100 : W100 m) (h131 : W131 m) (h159 : W159 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL1018 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h79) (Seeds.swap_first h100) h26 h0 (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL853 (r2712 m) (Seeds.swap_last h100) (Seeds.swap_last h159) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => t8412 ctx m h0 h7 h26 h44 h83 h100 h131 h159)

theorem t8414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h100 : W100 m) (h142 : W142 m) (h159 : W159 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL823 (r3752 m) (Seeds.swap_first h128) (Seeds.swap_first h142) (Seeds.swap_last h159) (Seeds.swap_first h44) (Seeds.swap_first h0))
    (fun h129 => ctx.cL573 (r552 m) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t8413 ctx m h0 h7 h26 h44 h100 h131 h159)

theorem t8415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t8414 ctx m h0 h7 h15 h26 h33 h44 h100 h142 h159)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t8416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r494 m) h44 (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => t8415 ctx m h0 h7 h15 h26 h33 h44 h100 h159)
    (fun h34 => ctx.cL927 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h0))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t8417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h100 : W100 m) (h159 : W159 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t8416 ctx m h0 h7 h15 h26 h44 h100 h159)
    (fun h16 => Seeds.unit72 (r4246 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L953 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h100 : W100 m) (h159 : W159 m) : False :=
  t8417 ctx m h0 h7 h26 h44 h100 h159

theorem t8418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h81 : W81 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => ctx.cL445 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_first h0) (Seeds.swap_last h46) (Seeds.swap_last h156))
    (fun h139 => ctx.cL189 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) h156 (Seeds.swap_first h26) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)

theorem t8419 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h46 : W46 m) (h81 : W81 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL401 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h17 (Seeds.swap_last (Seeds.swap_first h120)) h46 h156)
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t8418 ctx m h0 h7 h17 h26 h46 h81 h125 h156)

theorem t8420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h81 : W81 m) (h156 : W156 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL970 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h81) (Seeds.swap_last h156) h0)
    (fun h15 => ctx.cL20 (r1212 m) h46 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t8419 ctx m h0 h7 h17 h26 h46 h81 h156)

theorem L808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h81 : W81 m) (h156 : W156 m) : False :=
  t8420 ctx m h0 h7 h26 h46 h81 h156

theorem t8421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL74 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_first h100) h7 h26)
    (fun h15 => Seeds.unit82 (r4957 m) h26 h7 (Seeds.swap_last (Seeds.swap_first h0)) h125 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h15))
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL889 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_first h17) h26 h7 h125)

theorem t8422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h46 : W46 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t8421 ctx m h0 h7 h26 h32 h46 h61 h100 h125)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => ctx.cL36 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h63 h46 h100)
    (fun h64 => ctx.cK69 m h0 h7 h26 h64 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL329 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 (Seeds.swap_last h26) (Seeds.swap_first h46))
    (fun h32 => t8422 ctx m h0 h7 h26 h32 h46 h100 h125)
    (fun h33 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t8423 ctx m h0 h7 h26 h46 h100 h125

theorem t8424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h139 : W139 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => ctx.cL775 (r896 m) (Seeds.swap_last h120) h139 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h47) (Seeds.swap_first h183))
    (fun h121 => Seeds.unit6 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h139) (Seeds.swap_last h183))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem L1040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h139 : W139 m) (h183 : W183 m) : False :=
  t8424 ctx m h0 h7 h26 h47 h139 h183

theorem t8425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h121 : W121 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => ctx.cL759 (r1740 m) h180 (Seeds.swap_last h64) (Seeds.swap_first h121) (Seeds.swap_first h66) h0 (Seeds.swap_last h161))
    (fun h67 => ctx.cL705 (r1740 m) h180 (Seeds.swap_last h64) (Seeds.swap_first h121) (Seeds.swap_first h67) h0 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h100))
    (fun h68 => ctx.cL511 m h0 h7 h26 h64 h68 h100)
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r3974 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t8426 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h161 : W161 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => ctx.cL292 (r1850 m) (Seeds.swap_last h64) h180 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h161))
    (fun h121 => t8425 ctx m h0 h7 h26 h64 h100 h121 h161 h180)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cK69 m h0 h7 h26 h64 h125)

theorem t8427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => t8426 ctx m h0 h7 h26 h64 h100 h161 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL889 (r4158 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h183 => ctx.cL717 (r2604 m) (Seeds.swap_last h183) (Seeds.swap_last h100) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3392 m) h161 h185)

theorem L772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h100 : W100 m) (h161 : W161 m) : False :=
  t8427 ctx m h0 h7 h26 h64 h100 h161

theorem t8428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h101 : W101 m) (h156 : W156 m) : False :=
  branch20 m
    (fun h120 => ctx.cL288 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) h101 (Seeds.swap_first h64) (Seeds.swap_first h156) (Seeds.swap_last h120) (Seeds.swap_last h0))
    (fun h121 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cK69 m h0 h7 h26 h64 h125)

theorem L1035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h101 : W101 m) (h156 : W156 m) : False :=
  t8428 ctx m h0 h7 h26 h64 h101 h156

theorem t8429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h127 : W127 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => L922 ctx (r998 m) h127 h120 h158 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_last h64))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cK69 m h0 h7 h26 h64 h125)

theorem L771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h127 : W127 m) (h158 : W158 m) : False :=
  t8429 ctx m h0 h7 h26 h64 h127 h158

theorem t8430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cL872 (r2918 m) (Seeds.swap_first h79) (Seeds.swap_first h64) (Seeds.swap_last h7) h96 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => ctx.cL47 m h0 h7 h14 h99 h121)
    (fun h100 => ctx.cL970 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h100) h138 (Seeds.swap_last h0))
    (fun h101 => ctx.cL496 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) h101 (Seeds.swap_first h64) (Seeds.swap_last h158) (Seeds.swap_last h0))

theorem t8431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h121 : W121 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8430 ctx m h0 h7 h14 h26 h45 h64 h79 h121 h138 h158)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => ctx.cL595 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) h138 (Seeds.swap_first h26) h7 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => ctx.cL948 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h83) (Seeds.swap_first h121) (Seeds.swap_first h138) h0)

theorem t8432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h121 : W121 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8431 ctx m h0 h7 h14 h26 h45 h64 h121 h138 h158)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => ctx.cL591 m h0 h7 h16 h26 h138 h158)
    (fun h17 => ctx.cL282 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_first h64) h138 (Seeds.swap_last h0) (Seeds.swap_first h17))

theorem t8433 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h64 : W64 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t8432 ctx m h0 h7 h26 h45 h64 h121 h138 h158)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cK69 m h0 h7 h26 h64 h125)

theorem t8434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t8433 ctx m h0 h7 h26 h45 h64 h138 h158)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL460 m h0 h7 h26 h47 h64 h138)

theorem L1004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h138 : W138 m) (h158 : W158 m) : False :=
  t8434 ctx m h0 h7 h26 h64 h138 h158

theorem t8435 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => ctx.cK69 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_last h44) h35 (Seeds.swap_last h158))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => ctx.cL639 (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) (Seeds.swap_first h64) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h100 => ctx.cL141 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h100) (Seeds.swap_last h44) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h158))
    (fun h101 => ctx.cL506 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h121) h101 (Seeds.swap_last h44))

theorem t8436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h64 : W64 m) (h121 : W121 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL612 (r1016 m) (Seeds.swap_last h121) h158 (Seeds.swap_first h26) (Seeds.swap_first h31) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => ctx.cL235 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 h7 h44 h64)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t8435 ctx m h7 h26 h35 h44 h64 h121 h142 h158)

theorem t8437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h64 : W64 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h121 => t8436 ctx m h0 h7 h26 h44 h64 h121 h142 h158)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cK69 m h0 h7 h26 h64 h125)

theorem t8438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h142 : W142 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t8437 ctx m h0 h7 h26 h44 h64 h142 h158)
    (fun h45 => ctx.cL342 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) (Seeds.swap_first h45))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L1006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h142 : W142 m) (h158 : W158 m) : False :=
  t8438 ctx m h0 h7 h26 h64 h142 h158

theorem t8439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h32 : W32 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL41 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 (Seeds.swap_last (Seeds.swap_first h65)) h45)
    (fun h46 => ctx.cL565 (r300 m) h96 (Seeds.swap_last h26) h65 (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_first h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t8440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h46 : W46 m) (h65 : W65 m) (h70 : W70 m) (h96 : W96 m) : False :=
  branch20 m
    (fun h120 => ctx.cL200 m h0 h7 h26 h35 h46 h65 h120)
    (fun h121 => Seeds.five21 (r3854 m) (Seeds.swap_first h70) (Seeds.swap_last h96) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL41 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 (Seeds.swap_last (Seeds.swap_first h65)) h45)
    (fun h46 => t8440 ctx m h0 h7 h26 h35 h46 h65 h70 h96)
    (fun h47 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t8442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h96 : W96 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t8439 ctx m h0 h7 h15 h26 h32 h65 h70 h80 h96)
    (fun h33 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t8441 ctx m h0 h7 h15 h26 h35 h65 h70 h80 h96)

theorem t8443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) (h100 : W100 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => ctx.cL41 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h80 (Seeds.swap_last (Seeds.swap_first h65)) h45)
    (fun h46 => ctx.cL558 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_first h80) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h100) (Seeds.swap_first h46) (Seeds.swap_last h65) (Seeds.swap_last h26))
    (fun h47 => ctx.cL286 (r3678 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h47) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h15)) h26 h0)

theorem t8444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) : False :=
  branch16 m
    (fun h96 => t8442 ctx m h0 h7 h15 h26 h65 h70 h80 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t8443 ctx m h0 h7 h15 h26 h65 h70 h80 h100)
    (fun h101 => ctx.cL20 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70))

theorem t8445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h45 : W45 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) : False :=
  branch21 m
    (fun h126 => ctx.cL375 m h0 h7 h16 h65 h70 h126)
    (fun h127 => ctx.cL607 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_last h0) h70 h16 (Seeds.swap_first h127))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => ctx.cL344 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last h45) (Seeds.swap_last h26))
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.five21 (r3002 m) (Seeds.swap_first h45) (Seeds.swap_last h80) (Seeds.swap_first h65) (Seeds.swap_first h0) (Seeds.swap_first h131))

theorem t8446 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => t8445 ctx m h0 h7 h16 h26 h45 h65 h70 h80)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL1025 (r3638 m) (Seeds.swap_first h80) (Seeds.swap_first h70) (Seeds.swap_first h16) (Seeds.swap_first h47) (Seeds.swap_last h7) (Seeds.swap_last h26))

theorem t8447 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => t8444 ctx m h0 h7 h15 h26 h65 h70 h80)
    (fun h16 => t8446 ctx m h0 h7 h16 h26 h65 h70 h80)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem L888 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h80 : W80 m) : False :=
  t8447 ctx m h0 h7 h26 h65 h70 h80

theorem t8448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h98 : W98 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL685 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h46 => ctx.cL927 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_last h14) h46 (Seeds.swap_last h181))
    (fun h47 => Seeds.six11 (r3600 m) h7 h26 (Seeds.swap_last h181) (Seeds.swap_first h14) (Seeds.swap_first h47) (Seeds.swap_last h79))

theorem t8449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => ctx.cL396 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h181) h35 (Seeds.swap_last h14))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t8448 ctx m h0 h7 h14 h26 h35 h65 h70 h79 h98 h181)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL20 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70))

theorem t8450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL680 (r126 m) h7 h0 (Seeds.swap_last h14) h79 h31 h181)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => ctx.cL970 (r3624 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h70) (Seeds.swap_last h33) (Seeds.swap_last h181) h7)
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => t8449 ctx m h0 h7 h14 h26 h35 h65 h70 h79 h181)

theorem t8451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h31 : W31 m) (h44 : W44 m) (h65 : W65 m) (h70 : W70 m) : False :=
  branch16 m
    (fun h96 => ctx.cL414 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h65) (Seeds.swap_last h44) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL717 (r722 m) (Seeds.swap_first h0) h15 h7 h31 h44 h100)
    (fun h101 => ctx.cL20 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h101) (Seeds.swap_last h70))

theorem t8452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t8451 ctx m h0 h7 h15 h26 h31 h44 h65 h70)
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL20 (r1926 m) h70 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h35 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))

theorem t8453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h120 : W120 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r368 m) h26 h42 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_last h0) (Seeds.swap_first h70))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t8452 ctx m h0 h7 h15 h26 h44 h65 h70 h79)
    (fun h45 => ctx.cL20 (r2958 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h45) (Seeds.swap_first h15))
    (fun h46 => ctx.cL617 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h65) (Seeds.swap_first h46) h0 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h47 => ctx.cL138 (r3180 m) (Seeds.swap_first h181) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h26)) h47)

theorem t8454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h181 : W181 m) : False :=
  branch23 m
    (fun h138 => ctx.cL927 m h0 h7 h26 h65 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => ctx.cL342 (r914 m) (Seeds.swap_last h15) h140 h121 (Seeds.swap_last h181))
    (fun h141 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h142 => ctx.cL242 (r1634 m) (Seeds.swap_last (Seeds.swap_first h15)) h142 h129 (Seeds.swap_first h0) h70 (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h143 => ctx.cL73 (r2438 m) (Seeds.swap_first h129) (Seeds.swap_first h121) (Seeds.swap_last h70) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h79))

theorem t8455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h121 : W121 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h129 => t8454 ctx m h0 h7 h15 h26 h65 h70 h79 h121 h129 h181)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => ctx.cL190 (r126 m) h7 h0 (Seeds.swap_first h65) h70 h121 (Seeds.swap_last h131))

theorem t8456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => t8453 ctx m h0 h7 h15 h26 h65 h70 h79 h120 h181)
    (fun h121 => t8455 ctx m h0 h7 h15 h26 h65 h70 h79 h121 h181)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t8457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t8450 ctx m h0 h7 h14 h26 h65 h70 h79 h181)
    (fun h15 => t8456 ctx m h0 h7 h15 h26 h65 h70 h79 h181)
    (fun h16 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h17 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))

theorem t8458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t8457 ctx m h0 h7 h26 h65 h70 h79 h181)
    (fun h80 => L888 ctx m h0 h7 h26 h65 h70 h80)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => ctx.cL16 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65) h0)

theorem L866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h65 : W65 m) (h70 : W70 m) (h181 : W181 m) : False :=
  t8458 ctx m h0 h7 h26 h65 h70 h181

theorem t8459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h100 : W100 m) (h125 : W125 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => ctx.cL641 m h0 h7 h26 h100 h125 h128)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h100 : W100 m) (h125 : W125 m) : False :=
  t8459 ctx m h0 h7 h26 h68 h100 h125

theorem t8460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r564 m) (Seeds.swap_last h98) (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => ctx.cL103 (r2888 m) (Seeds.swap_first h26) (Seeds.swap_first h45) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_last h0) (Seeds.swap_first h69))
    (fun h46 => ctx.cL312 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_last h0) h46 (Seeds.swap_last h14) (Seeds.swap_first h120))
    (fun h47 => Seeds.unit100 (r1899 m) h61 h47 h69 (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h26)))

theorem t8461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h156 : W156 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r641 m) h69 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h139 => Seeds.unit111 (r4244 m) (Seeds.swap_first h130) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => ctx.cL704 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h141 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL900 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h120) (Seeds.swap_last h26))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L810 ctx, L863 ctx, L906 ctx, L922 ctx, L945 ctx, L1001 ctx, L916 ctx, L953 ctx, L808 ctx, L732 ctx, L1040 ctx, L772 ctx, L1035 ctx, L771 ctx, L1004 ctx, L1006 ctx, L888 ctx, L866 ctx, L725 ctx, t8460 ctx, t8461 ctx⟩

end SevenDirections.Checked.B107
