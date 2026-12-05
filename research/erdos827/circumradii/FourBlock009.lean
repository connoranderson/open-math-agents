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
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 10. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B9

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  ct721 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W182 m → False
  ct725 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W63 m → W66 m → W121 m → W138 m → W182 m → False
  ct728 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W63 m → W67 m → W121 m → W138 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL222 : ∀ m : Model G, W0 m → W7 m → W33 m → W81 m → W159 m → False
  ct812 : ∀ m : Model G, W7 m → W15 m → W43 m → W80 m → W123 m → W185 m → False
  ct813 : ∀ m : Model G, W0 m → W7 m → W17 m → W25 m → W43 m → W64 m → W80 m → W99 m → W123 m → W185 m → False

theorem t729 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.ct725 m h0 h7 h16 h29 h63 h66 h121 h138 h182)
    (fun h67 => ctx.ct728 m h0 h7 h16 h29 h63 h67 h121 h138 h182)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t730 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h97 : W97 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit100 (r2740 m) h97 (Seeds.swap_first h16) h29 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h80)))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.five37 (r3606 m) (Seeds.swap_first h16) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h138) h29)

theorem t731 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.five21 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96))
    (fun h97 => t730 ctx m h7 h16 h29 h64 h97 h121 h129 h138 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six6 (r204 m) (Seeds.swap_first h100) h121 h0 h67 h64 (Seeds.swap_last h182) (Seeds.swap_first h29))
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t732 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => t731 ctx m h0 h7 h16 h29 h64 h67 h121 h129 h138 h182)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t733 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h64 : W64 m) (h100 : W100 m) (h121 : W121 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => Seeds.six6 (r204 m) (Seeds.swap_first h100) h121 h0 h67 h64 (Seeds.swap_last h182) (Seeds.swap_first h29))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.six6 (r1514 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h29) h64 h69 h0 h32 h121)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t734 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h32 : W32 m) (h43 : W43 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.five21 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t733 ctx m h0 h16 h29 h32 h64 h100 h121 h131 h182)
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t735 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h43 : W43 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => t734 ctx m h0 h7 h16 h29 h32 h43 h64 h121 h131 h182)
    (fun h33 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t736 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t735 ctx m h0 h7 h16 h29 h43 h64 h121 h131 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit72 (r2849 m) h182 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h138) (Seeds.swap_last h29) (Seeds.swap_last h131))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t737 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => t732 ctx m h0 h7 h16 h29 h64 h121 h129 h138 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t736 ctx m h0 h7 h16 h29 h64 h121 h131 h138 h182)

theorem t738 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t729 ctx m h0 h7 h16 h29 h63 h121 h138 h182)
    (fun h64 => t737 ctx m h0 h7 h16 h29 h64 h121 h138 h182)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t739 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h100 : W100 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL20 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.five13 (r726 m) (Seeds.swap_first h0) h45 h31 h161 h100)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL66 (r4080 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h138) (Seeds.swap_first h29) (Seeds.swap_first h62))

theorem t740 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h31 : W31 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t739 ctx m h0 h7 h16 h29 h31 h62 h80 h100 h138 h161)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t741 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h62 : W62 m) (h80 : W80 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => Seeds.five34 (r2312 m) (Seeds.swap_first h129) (Seeds.swap_last h29) h182 (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h80))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t742 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t740 ctx m h0 h7 h16 h29 h31 h62 h80 h122 h138 h161 h182)
    (fun h32 => Seeds.unit60 (r2040 m) h62 h32 h161)
    (fun h33 => t741 ctx m h0 h7 h29 h33 h62 h80 h138 h182)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t743 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h62 : W62 m) (h80 : W80 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit66 (r723 m) h160 h80 h62 (Seeds.swap_last h29))
    (fun h161 => t742 ctx m h0 h7 h16 h29 h62 h80 h122 h138 h161 h182)

theorem t744 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h43 : W43 m) (h62 : W62 m) (h81 : W81 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h32 => Seeds.unit60 (r2040 m) h62 h32 h161)
    (fun h33 => ctx.cL243 (r1874 m) (Seeds.swap_last h81) (Seeds.swap_last h182) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t745 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t744 ctx m h0 h16 h29 h43 h62 h81 h161 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t746 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL66 (r1112 m) h122 h138 h160 (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h161 => t745 ctx m h0 h7 h16 h29 h62 h81 h138 h161 h182)

theorem t747 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h62 : W62 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => t743 ctx m h0 h7 h16 h29 h62 h80 h122 h138 h182)
    (fun h81 => t746 ctx m h0 h7 h16 h29 h62 h81 h122 h138 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit60 (r2784 m) (Seeds.swap_last h122) h16 h83)

theorem t748 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h96 : W96 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit100 (r824 m) (Seeds.swap_last h29) h66 (Seeds.swap_last h122) h138 h96)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t749 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t748 ctx m h0 h16 h29 h63 h96 h122 h138 h182)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t750 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL152 (r1112 m) h122 h138 h160 (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h161 => t749 ctx m h0 h7 h16 h29 h63 h122 h138 h161 h182)

theorem t751 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t747 ctx m h0 h7 h16 h29 h62 h122 h138 h182)
    (fun h63 => t750 ctx m h0 h7 h16 h29 h63 h122 h138 h182)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t752 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six6 (r924 m) (Seeds.swap_first h160) h61 (Seeds.swap_first h0) h127 h124 (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => Seeds.unit100 (r359 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h79) (Seeds.swap_last h7) (Seeds.swap_last h160))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t752 ctx m h0 h7 h29 h61 h79 h101 h124 h138 h160 h182)
    (fun h80 => ctx.cL14 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => Seeds.six66 (r3414 m) h101 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h61) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t754 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => ctx.cL3 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t753 ctx m h0 h7 h29 h61 h66 h101 h124 h138 h160 h182)

theorem t755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit100 (r110 m) (Seeds.swap_first h29) h138 (Seeds.swap_last h61) h66 h157)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t754 ctx m h0 h7 h16 h29 h61 h66 h124 h138 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t756 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h79 : W79 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t757 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL243 (r1754 m) (Seeds.swap_last h69) h182 (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t756 ctx m h7 h29 h47 h61 h79 h182)

theorem t758 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.five13 (r368 m) h43 (Seeds.swap_last h61) h83 (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL243 (r1754 m) (Seeds.swap_last h69) h182 (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t759 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h69 : W69 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t757 ctx m h7 h16 h29 h61 h69 h79 h138 h182)
    (fun h80 => ctx.cL14 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => Seeds.unit60 (r1387 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t758 ctx m h7 h16 h61 h69 h83 h138 h182)

theorem t760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t755 ctx m h0 h7 h16 h29 h61 h66 h124 h138 h182)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t759 ctx m h7 h16 h29 h61 h69 h124 h138 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h79 : W79 m) (h101 : W101 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit100 (r3112 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h127))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => Seeds.unit100 (r359 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h79) (Seeds.swap_last h7) (Seeds.swap_last h160))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h101 : W101 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t761 ctx m h0 h7 h29 h79 h101 h138 h160 h182)
    (fun h80 => Seeds.five21 (r6 m) h0 h63 h80 h138 h160)
    (fun h81 => Seeds.unit6 (r890 m) h138 h45 h81)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h101 : W101 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t762 ctx m h0 h7 h29 h45 h63 h101 h138 h160 h182)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_first h47))

theorem t764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => ctx.cL3 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => t763 ctx m h0 h7 h16 h29 h63 h101 h138 h160 h182)

theorem t765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h67 : W67 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => ctx.cL243 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h16) h29 (Seeds.swap_last h124))
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t764 ctx m h0 h7 h16 h29 h63 h66 h124 h138 h160 h182)
    (fun h67 => t765 ctx m h0 h7 h16 h29 h67 h124 h160 h182)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t766 ctx m h0 h7 h16 h29 h63 h124 h138 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t760 ctx m h0 h7 h16 h29 h61 h124 h138 h182)
    (fun h62 => Seeds.unit74 (r2765 m) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0) (Seeds.swap_last h138))
    (fun h63 => t767 ctx m h0 h7 h16 h29 h63 h124 h138 h182)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t738 ctx m h0 h7 h16 h29 h121 h138 h182)
    (fun h122 => t751 ctx m h0 h7 h16 h29 h122 h138 h182)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t768 ctx m h0 h7 h16 h29 h124 h138 h182)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t770 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.five17 (r1680 m) h63 (Seeds.swap_first h7) h29 (Seeds.swap_last h32) (Seeds.swap_last h161))
    (fun h33 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h34 => Seeds.unit92 (r3522 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h0) h34 (Seeds.swap_last h63) (Seeds.swap_last h7) h161)
    (fun h35 => ctx.cL36 (r1448 m) (Seeds.swap_first h7) h17 (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t771 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six25 (r864 m) h129 h182 h138 h160 h121 h63)
    (fun h161 => t770 ctx m h0 h7 h17 h29 h63 h121 h129 h138 h161)

theorem t772 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit61 (r609 m) (Seeds.swap_first h63) h97 (Seeds.swap_last h67) (Seeds.swap_first h182) h161)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r678 m) h17 h0 h66 (Seeds.swap_last h131) (Seeds.swap_last h121))
    (fun h67 => t772 ctx m h7 h29 h63 h67 h161 h182)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit66 (r63 m) (Seeds.swap_first h71) (Seeds.swap_last h121) h138 (Seeds.swap_first h17))

theorem t774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => t773 ctx m h0 h7 h17 h29 h63 h121 h131 h138 h161 h182)

theorem t775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => t771 ctx m h0 h7 h17 h29 h63 h121 h129 h138 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t774 ctx m h0 h7 h17 h29 h63 h121 h131 h138 h182)

theorem t776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h83 : W83 m) (h97 : W97 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit80 (r2660 m) (Seeds.swap_last h0) (Seeds.swap_last h64) (Seeds.swap_first h17) (Seeds.swap_first h121) h97 h160)
    (fun h161 => Seeds.six70 (r3126 m) (Seeds.swap_last h83) (Seeds.swap_first h64) h17 h129 (Seeds.swap_last h182) (Seeds.swap_last h161) (Seeds.swap_first h29))

theorem t777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h97 : W97 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit100 (r3235 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h29) h17)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t776 ctx m h0 h17 h29 h64 h83 h97 h121 h129 h138 h182)

theorem t778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t777 ctx m h0 h7 h17 h29 h64 h97 h121 h129 h138 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six6 (r204 m) (Seeds.swap_first h100) h121 h0 h67 h64 (Seeds.swap_last h182) (Seeds.swap_first h29))
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => t778 ctx m h0 h7 h17 h29 h64 h67 h121 h129 h138 h182)
    (fun h68 => ctx.cL152 m h0 h7 h29 h68 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit66 (r63 m) (Seeds.swap_first h71) (Seeds.swap_last h121) h138 (Seeds.swap_first h17))

theorem t780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h96 : W96 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit83 (r2152 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h69) h17 (Seeds.swap_last (Seeds.swap_first h131)) h0)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit66 (r63 m) (Seeds.swap_first h71) (Seeds.swap_last h121) h138 (Seeds.swap_first h17))

theorem t781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t780 ctx m h0 h17 h29 h64 h96 h121 h131 h138 h182)
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit107 (r2155 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h157)) h64 h17 (Seeds.swap_first h121))
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t782 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h67 : W67 m) (h97 : W97 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit72 (r2849 m) h182 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h138) (Seeds.swap_last h29) (Seeds.swap_last h131))
    (fun h46 => Seeds.five21 (r2192 m) (Seeds.swap_first h67) h182 (Seeds.swap_first h121) (Seeds.swap_last h7) (Seeds.swap_first h46))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t782 ctx m h7 h17 h29 h67 h97 h121 h131 h138 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six6 (r204 m) (Seeds.swap_first h100) h121 h0 h67 h64 (Seeds.swap_last h182) (Seeds.swap_first h29))
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h67 => t783 ctx m h0 h7 h17 h29 h64 h67 h121 h131 h138 h182)
    (fun h68 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h69 => Seeds.unit66 (r483 m) h64 (Seeds.swap_first h161) (Seeds.swap_first h131) h69)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit66 (r63 m) (Seeds.swap_first h71) (Seeds.swap_last h121) h138 (Seeds.swap_first h17))

theorem t785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h131 : W131 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => t781 ctx m h0 h7 h17 h29 h64 h121 h131 h138 h157 h182)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))
    (fun h161 => t784 ctx m h0 h7 h17 h29 h64 h121 h131 h138 h161 h182)

theorem t786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => t779 ctx m h0 h7 h17 h29 h64 h121 h129 h138 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => t785 ctx m h0 h7 h17 h29 h64 h121 h131 h138 h182)

theorem t787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t775 ctx m h0 h7 h17 h29 h63 h121 h138 h182)
    (fun h64 => t786 ctx m h0 h7 h17 h29 h64 h121 h138 h182)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t788 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h34 : W34 m) (h62 : W62 m) (h69 : W69 m) (h96 : W96 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.six11 (r168 m) (Seeds.swap_first h138) (Seeds.swap_last h182) h34 (Seeds.swap_last h7) h80 h17)
    (fun h81 => Seeds.five8 (r2918 m) (Seeds.swap_first h81) h96 (Seeds.swap_first h122) h69 h0)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit61 (r2785 m) (Seeds.swap_last h62) (Seeds.swap_first h69) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h83) (Seeds.swap_last h17))

theorem t789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h62 : W62 m) (h69 : W69 m) (h96 : W96 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.six24 (r2522 m) h29 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h17) (Seeds.swap_last h32) (Seeds.swap_first h96))
    (fun h33 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h34 => t788 ctx m h0 h7 h17 h34 h62 h69 h96 h122 h138 h182)
    (fun h35 => ctx.cL36 (r1448 m) (Seeds.swap_first h7) h17 (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h69 : W69 m) (h96 : W96 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t789 ctx m h0 h7 h17 h29 h62 h69 h96 h122 h138 h182)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h96 : W96 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit100 (r824 m) (Seeds.swap_last h29) h66 (Seeds.swap_last h122) h138 h96)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => ctx.cL263 (r126 m) h7 h0 h17 h68 h122)
    (fun h69 => t790 ctx m h0 h7 h17 h29 h69 h96 h122 h138 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit100 (r3471 m) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h17)))

theorem t792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t791 ctx m h0 h7 h17 h29 h96 h122 h138 h182)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit100 (r1791 m) (Seeds.swap_first h122) (Seeds.swap_last h100) (Seeds.swap_first h138) (Seeds.swap_last h17) (Seeds.swap_last h29))
    (fun h101 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))

theorem t793 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h43 : W43 m) (h61 : W61 m) (h124 : W124 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit80 (r2684 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h61) h157 h100)
    (fun h101 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)

theorem t794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t793 ctx m h0 h7 h17 h29 h43 h61 h124 h157 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.unit66 (r423 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h157) (Seeds.swap_first h46))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t795 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h61 : W61 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit100 (r359 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h79) (Seeds.swap_last h7) (Seeds.swap_last h160))
    (fun h80 => ctx.cL14 (r1856 m) (Seeds.swap_last h124) (Seeds.swap_last h182) (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h101 : W101 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.six6 (r924 m) (Seeds.swap_first h160) h61 (Seeds.swap_first h0) h127 h124 (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => t795 ctx m h7 h61 h101 h124 h129 h160 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit107 (r2157 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h97)) h124 (Seeds.swap_last h17) (Seeds.swap_first h61))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t796 ctx m h0 h7 h29 h61 h101 h124 h138 h160 h182)

theorem t798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => t794 ctx m h0 h7 h17 h29 h61 h124 h138 h157 h182)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t797 ctx m h0 h7 h17 h29 h61 h124 h138 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t799 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => Seeds.unit111 (r4301 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h0))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.six1 (r1464 m) h160 h101 h63 h17 (Seeds.swap_last h124) h182)

theorem t800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t799 ctx m h0 h7 h17 h29 h63 h66 h124 h127 h160 h182)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL3 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.six14 (r1802 m) (Seeds.swap_last (Seeds.swap_first h160)) h17 h127 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h182) (Seeds.swap_first h138))

theorem t801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h68 => ctx.cL152 m h0 h7 h29 h68 h129)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.six49 (r482 m) h124 (Seeds.swap_first h160) (Seeds.swap_last h97) h0 (Seeds.swap_last h138) (Seeds.swap_first h71))

theorem t802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.five40 (r242 m) (Seeds.swap_last h32) h29 (Seeds.swap_last h96) h17 (Seeds.swap_last h124))
    (fun h97 => t801 ctx m h0 h7 h29 h63 h97 h124 h129 h138 h160 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.six1 (r1464 m) h160 h101 h63 h17 (Seeds.swap_last h124) h182)

theorem t803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h96 : W96 m) (h124 : W124 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h67 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h68 => ctx.cL152 m h0 h7 h29 h68 h129)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.five32 (r1760 m) h182 (Seeds.swap_last h71) (Seeds.swap_first h7) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h43)))

theorem t804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h43 : W43 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t803 ctx m h0 h7 h29 h43 h63 h96 h124 h129 h182)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.six1 (r1464 m) h160 h101 h63 h17 (Seeds.swap_last h124) h182)

theorem t805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h34 : W34 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t804 ctx m h0 h7 h17 h29 h43 h63 h124 h129 h160 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.six74 (r2184 m) h45 (Seeds.swap_first h138) (Seeds.swap_first h129) (Seeds.swap_first h63) h29 h17 h160)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) (Seeds.swap_last h31))
    (fun h32 => t802 ctx m h0 h7 h17 h29 h32 h63 h124 h129 h138 h160 h182)
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => t805 ctx m h0 h7 h17 h29 h34 h63 h124 h129 h138 h160 h182)
    (fun h35 => ctx.cL36 (r1448 m) (Seeds.swap_first h7) h17 (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t800 ctx m h0 h7 h17 h29 h63 h124 h127 h138 h160 h182)
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => t806 ctx m h0 h7 h17 h29 h63 h124 h129 h138 h160 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t807 ctx m h0 h7 h17 h29 h63 h124 h138 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t798 ctx m h0 h7 h17 h29 h61 h124 h138 h182)
    (fun h62 => Seeds.unit74 (r2765 m) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0) (Seeds.swap_last h138))
    (fun h63 => t808 ctx m h0 h7 h17 h29 h63 h124 h138 h182)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t787 ctx m h0 h7 h17 h29 h121 h138 h182)
    (fun h122 => t792 ctx m h0 h7 h17 h29 h122 h138 h182)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t809 ctx m h0 h7 h17 h29 h124 h138 h182)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.ct721 m h0 h7 h14 h29 h138 h182)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t769 ctx m h0 h7 h16 h29 h138 h182)
    (fun h17 => t810 ctx m h0 h7 h17 h29 h138 h182)

theorem L165 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h138 : W138 m) (h182 : W182 m) : False :=
  t811 ctx m h0 h7 h29 h138 h182

theorem L222 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h81 : W81 m) (h159 : W159 m) : False :=
  Seeds.unit100 (r1782 m) (Seeds.swap_first h0) h159 (Seeds.swap_first h7) h81 (Seeds.swap_first h33)

theorem t812 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h43 : W43 m) (h80 : W80 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => Seeds.unit61 (r659 m) (Seeds.swap_first h15) h80 (Seeds.swap_last h7) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h140 => ctx.cL15 (r170 m) (Seeds.swap_last h7) h80 h140 (Seeds.swap_last h123))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h25 : W25 m) (h43 : W43 m) (h64 : W64 m) (h80 : W80 m) (h99 : W99 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.six11 (r1446 m) h43 h32 h185 (Seeds.swap_first h7) h17 h80)
    (fun h33 => ctx.cL20 (r2954 m) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h99) h33)
    (fun h34 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))
    (fun h35 => Seeds.five0 (r1728 m) (Seeds.swap_last (Seeds.swap_first h7)) h17 (Seeds.swap_last (Seeds.swap_first h25)) h35)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L165 ctx, L222 ctx, t812 ctx, t813 ctx⟩

end SevenDirections.Checked.B9
