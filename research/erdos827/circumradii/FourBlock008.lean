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
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 9. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B8

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL7 : ∀ m : Model G, W0 m → W7 m → W16 m → W71 m → W99 m → False
  cL4 : ∀ m : Model G, W0 m → W7 m → W26 m → W123 m → W182 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  ct631 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W31 m → W128 m → W138 m → False
  ct632 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W68 m → W96 m → W128 m → W138 m → False
  ct638 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W43 m → W68 m → W128 m → W138 m → False
  ct642 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W46 m → W68 m → W79 m → W128 m → W138 m → False
  ct645 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W46 m → W68 m → W97 m → W128 m → W138 m → W161 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  ct721 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W182 m → False
  ct725 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W63 m → W66 m → W121 m → W138 m → W182 m → False
  ct728 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W63 m → W67 m → W121 m → W138 m → W182 m → False

theorem t646 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h97 : W97 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => ctx.cK54 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h157) (Seeds.swap_first h97) (Seeds.swap_last h46) (Seeds.swap_first h33))
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six64 (r926 m) h128 (Seeds.swap_last h17) (Seeds.swap_last h33) (Seeds.swap_first h160) (Seeds.swap_last h46) (Seeds.swap_last h138))
    (fun h161 => ctx.ct645 m h0 h7 h17 h29 h33 h46 h68 h97 h128 h138 h161)

theorem t647 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h83 : W83 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.ct632 m h0 h7 h17 h29 h33 h68 h96 h128 h138)
    (fun h97 => t646 ctx m h0 h7 h17 h29 h33 h46 h68 h97 h128 h138)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t648 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.ct642 m h0 h7 h17 h29 h33 h46 h68 h79 h128 h138)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.five40 (r1214 m) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t647 ctx m h0 h7 h17 h29 h33 h46 h68 h83 h128 h138)

theorem t649 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.ct638 m h0 h7 h17 h29 h33 h43 h68 h128 h138)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => t648 ctx m h0 h7 h17 h29 h33 h46 h68 h128 h138)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t650 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t649 ctx m h0 h7 h17 h29 h33 h68 h128 h138)
    (fun h69 => ctx.cL20 (r1920 m) h17 (Seeds.swap_last h69) (Seeds.swap_last h33))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t651 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.ct631 m h0 h7 h17 h29 h31 h128 h138)
    (fun h32 => Seeds.unit6 (r480 m) h32 h0 (Seeds.swap_first h128))
    (fun h33 => t650 ctx m h0 h7 h17 h29 h33 h128 h138)
    (fun h34 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h35 => ctx.cL36 (r1448 m) (Seeds.swap_first h7) h17 (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t652 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h17 => t651 ctx m h0 h7 h17 h29 h128 h138)

theorem L66 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h128 : W128 m) (h138 : W138 m) : False :=
  t652 ctx m h0 h7 h29 h128 h138

theorem t653 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h81 : W81 m) (h100 : W100 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cK63 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t654 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t653 ctx m h7 h14 h29 h31 h81 h100 h138 h161)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t655 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h43 : W43 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six18 (r390 m) h43 (Seeds.swap_last h182) (Seeds.swap_first h81) h66 (Seeds.swap_first h122) h62 h34 (Seeds.swap_last h7))
    (fun h67 => ctx.cL20 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit60 (r1387 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.six39 (r2966 m) (Seeds.swap_last h0) (Seeds.swap_first h138) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h71) (Seeds.swap_last h7))

theorem t656 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t655 ctx m h0 h7 h14 h29 h34 h43 h62 h81 h122 h127 h138 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cK63 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t657 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t654 ctx m h0 h7 h14 h29 h31 h81 h122 h138 h161 h182)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t656 ctx m h0 h7 h14 h29 h34 h62 h81 h122 h127 h138 h161 h182)
    (fun h35 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t658 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => L66 ctx (r1112 m) h122 h138 h160 (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h161 => t657 ctx m h0 h7 h14 h29 h62 h81 h122 h127 h138 h161 h182)

theorem t659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL152 (r1112 m) h122 h138 h160 (Seeds.swap_first h0) (Seeds.swap_last h63))
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t660 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h81 : W81 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t658 ctx m h0 h7 h14 h29 h62 h81 h122 h127 h138 h182)
    (fun h63 => t659 ctx m h0 h7 h14 h29 h63 h122 h138 h182)
    (fun h64 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t661 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h34 : W34 m) (h83 : W83 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six49 (r3176 m) (Seeds.swap_last h34) (Seeds.swap_first h66) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h67 => ctx.cL20 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five21 (r1634 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h69) h34 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit60 (r1374 m) (Seeds.swap_last h29) (Seeds.swap_last h71) (Seeds.swap_last h83))

theorem t662 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h83 : W83 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit59 (r1056 m) h83 h127 h14 (Seeds.swap_last h122) (Seeds.swap_first h31))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t661 ctx m h7 h14 h29 h34 h83 h127 h138 h182)
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t663 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h122 : W122 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t660 ctx m h0 h7 h14 h29 h81 h122 h127 h138 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t662 ctx m h0 h7 h14 h29 h83 h122 h127 h138 h182)

theorem t664 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.six5 (r84 m) (Seeds.swap_last h127) h0 (Seeds.swap_first h100) (Seeds.swap_last h61) h31 h14)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => ctx.cL47 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h157 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t665 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h101 : W101 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => Seeds.five35 (r158 m) h61 (Seeds.swap_last h14) h29 (Seeds.swap_first h46) (Seeds.swap_first h157))
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t666 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h69 : W69 m) (h127 : W127 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t664 ctx m h0 h7 h14 h61 h69 h100 h127 h157)
    (fun h101 => t665 ctx m h7 h14 h29 h61 h101 h138 h157 h182)

theorem t667 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h127 : W127 m) (h138 : W138 m) (h157 : W157 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit100 (r110 m) (Seeds.swap_first h29) h138 (Seeds.swap_last h61) h66 h157)
    (fun h67 => ctx.cL20 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => t666 ctx m h0 h7 h14 h29 h61 h69 h127 h138 h157 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.five34 (r2220 m) h29 h71 (Seeds.swap_first h157) (Seeds.swap_first h182) h138)

theorem t668 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => t667 ctx m h0 h7 h14 h29 h61 h127 h138 h157 h182)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six6 (r924 m) (Seeds.swap_first h160) h61 (Seeds.swap_first h0) h127 h124 (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t669 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h101 : W101 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit59 (r353 m) (Seeds.swap_first h138) (Seeds.swap_last h31) (Seeds.swap_first h45) h66 h29)
    (fun h46 => Seeds.six75 (r1728 m) (Seeds.swap_last h14) h182 (Seeds.swap_last h63) (Seeds.swap_last h124) (Seeds.swap_last h101) (Seeds.swap_first h66) (Seeds.swap_first h127) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_first h47))

theorem t670 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => t669 ctx m h7 h14 h29 h31 h63 h66 h101 h124 h127 h138 h160 h182)

theorem t671 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h71 : W71 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.six49 (r482 m) h124 (Seeds.swap_first h160) (Seeds.swap_last h97) h0 (Seeds.swap_last h138) (Seeds.swap_first h71))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit72 (r3585 m) h138 (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last h127) (Seeds.swap_last h101) (Seeds.swap_first h124))

theorem t672 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t670 ctx m h7 h14 h29 h31 h63 h66 h124 h127 h138 h160 h182)
    (fun h67 => ctx.cL20 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => t671 ctx m h0 h7 h29 h31 h63 h71 h124 h127 h138 h160 h182)

theorem t673 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h34 : W34 m) (h63 : W63 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.five13 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h127) (Seeds.swap_first h66) (Seeds.swap_last h34) (Seeds.swap_last h14))
    (fun h67 => ctx.cL20 (r504 m) (Seeds.swap_last h14) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.six39 (r2966 m) (Seeds.swap_last h0) (Seeds.swap_first h138) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h71) (Seeds.swap_last h7))

theorem t674 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t672 ctx m h0 h7 h14 h29 h31 h63 h124 h127 h138 h160 h182)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t673 ctx m h0 h7 h14 h34 h63 h127 h138 h182)
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t675 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t674 ctx m h0 h7 h14 h29 h63 h124 h127 h138 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t676 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t668 ctx m h0 h7 h14 h29 h61 h124 h127 h138 h182)
    (fun h62 => ctx.cL4 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h0) h14)
    (fun h63 => t675 ctx m h0 h7 h14 h29 h63 h124 h127 h138 h182)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t677 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h127 : W127 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => t663 ctx m h0 h7 h14 h29 h122 h127 h138 h182)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t676 ctx m h0 h7 h14 h29 h124 h127 h138 h182)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t678 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.six8 (r152 m) (Seeds.swap_first h157) (Seeds.swap_last h14) h182 (Seeds.swap_first h121) (Seeds.swap_last h129) h79)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six25 (r864 m) h129 h182 h138 h160 h121 h63)
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t679 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t678 ctx m h7 h14 h29 h63 h79 h121 h129 h138 h182)
    (fun h64 => Seeds.unit61 (r1428 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) h121 (Seeds.swap_last h64) (Seeds.swap_last h66))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t680 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h61 : W61 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h34 => ctx.cL47 (r170 m) (Seeds.swap_last h7) h79 h61 h34 (Seeds.swap_first h138))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem t681 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit100 (r110 m) (Seeds.swap_first h29) h138 (Seeds.swap_last h61) h66 h157)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t680 ctx m h0 h7 h14 h61 h79 h129 h138 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t682 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six66 (r2580 m) h29 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h34 => ctx.cL20 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_last h101) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit6 (r3438 m) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t683 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h124 : W124 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => t682 ctx m h0 h7 h14 h29 h63 h101 h124 h129)

theorem t684 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h79 : W79 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t681 ctx m h0 h7 h14 h29 h61 h66 h79 h124 h129 h138 h182)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t683 ctx m h0 h7 h14 h29 h63 h66 h124 h129 h182)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t685 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h79 : W79 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t679 ctx m h0 h7 h14 h29 h66 h79 h121 h129 h138 h182)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t684 ctx m h0 h7 h14 h29 h66 h79 h124 h129 h138 h182)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t686 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.six5 (r1832 m) (Seeds.swap_first h43) (Seeds.swap_last h81) (Seeds.swap_first h0) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cK63 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL7 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h100) (Seeds.swap_last h46) h138)
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t687 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit100 (r824 m) (Seeds.swap_last h29) h66 (Seeds.swap_last h122) h138 h96)
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t686 ctx m h0 h7 h14 h29 h62 h66 h81 h100 h138 h161)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t688 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h66 : W66 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit0 (r1118 m) h122 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => L66 ctx (r1112 m) h122 h138 h160 (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h161 => t687 ctx m h0 h7 h14 h29 h62 h66 h81 h122 h138 h161 h182)

theorem t689 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h81 : W81 m) (h122 : W122 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h62 => t688 ctx m h0 h7 h14 h29 h62 h66 h81 h122 h138 h182)
    (fun h63 => t659 ctx m h0 h7 h14 h29 h63 h122 h138 h182)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t690 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.six66 (r3414 m) h101 (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h61) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h66)))

theorem t691 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit100 (r110 m) (Seeds.swap_first h29) h138 (Seeds.swap_last h61) h66 h157)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t690 ctx m h7 h29 h61 h66 h81 h124 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t692 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL12 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) h81 (Seeds.swap_last h100))
    (fun h101 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)

theorem t693 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t692 ctx m h7 h29 h63 h66 h81 h124 h129 h160 h182)
    (fun h161 => Seeds.unit6 (r2000 m) (Seeds.swap_last h182) h124 (Seeds.swap_first h161))

theorem t694 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h66 : W66 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t691 ctx m h7 h29 h61 h66 h81 h124 h138 h182)
    (fun h62 => ctx.cL12 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h124)) h0)
    (fun h63 => t693 ctx m h7 h29 h63 h66 h81 h124 h129 h138 h182)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t695 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h81 : W81 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit72 (r3536 m) (Seeds.swap_last h121) (Seeds.swap_first h66) (Seeds.swap_first h0) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h122 => t689 ctx m h0 h7 h14 h29 h66 h81 h122 h138 h182)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t694 ctx m h0 h7 h29 h66 h81 h124 h129 h138 h182)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t696 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h121 : W121 m) (h129 : W129 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.six4 (r2600 m) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h66))
    (fun h64 => Seeds.six17 (r2726 m) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h66))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t697 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t696 ctx m h0 h7 h14 h29 h33 h66 h83 h96 h121 h129)
    (fun h122 => Seeds.unit100 (r824 m) (Seeds.swap_last h29) h66 (Seeds.swap_last h122) h138 h96)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit66 (r805 m) (Seeds.swap_first h124) (Seeds.swap_last h66) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t698 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h61 : W61 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit100 (r110 m) (Seeds.swap_first h29) h138 (Seeds.swap_last h61) h66 h157)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h161 => Seeds.six9 (r2214 m) h29 (Seeds.swap_first h33) h43 (Seeds.swap_last h161) (Seeds.swap_first h138) h66 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h14) h100 h83)

theorem t699 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t698 ctx m h0 h7 h14 h29 h33 h43 h61 h66 h83 h100 h138 h182)
    (fun h62 => Seeds.six65 (r168 m) (Seeds.swap_first h29) (Seeds.swap_first h138) (Seeds.swap_last h182) h33 h129 (Seeds.swap_last h7) h100 h62)
    (fun h63 => ctx.cL20 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h63))
    (fun h64 => Seeds.unit98 (r1168 m) h138 h7 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h43) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t700 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h83 : W83 m) (h100 : W100 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t699 ctx m h0 h7 h14 h29 h33 h43 h66 h83 h100 h129 h138 h182)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit6 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.unit6 (r1044 m) (Seeds.swap_last h33) (Seeds.swap_last h46) (Seeds.swap_last h100))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t701 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h66 : W66 m) (h83 : W83 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t697 ctx m h0 h7 h14 h29 h33 h66 h83 h96 h129 h138)
    (fun h97 => ctx.cL20 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t700 ctx m h0 h7 h14 h29 h33 h66 h83 h100 h129 h138 h182)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t702 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h83 : W83 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t701 ctx m h0 h7 h14 h29 h33 h66 h83 h129 h138 h182)
    (fun h34 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t703 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h66 : W66 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t685 ctx m h0 h7 h14 h29 h66 h79 h129 h138 h182)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t695 ctx m h0 h7 h14 h29 h66 h81 h129 h138 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t702 ctx m h0 h7 h14 h29 h66 h83 h129 h138 h182)

theorem t704 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h81 : W81 m) (h100 : W100 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.six63 (r168 m) (Seeds.swap_last h14) h161 h129 h62 (Seeds.swap_last h7) (Seeds.swap_first h29) h43)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cK63 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h138) (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL11 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_first h182) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t705 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t704 ctx m h7 h14 h29 h62 h81 h100 h129 h138 h161 h182)
    (fun h101 => Seeds.unit0 (r3362 m) h101 h161)

theorem t706 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => L66 ctx (r1112 m) h122 h138 h160 (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h161 => t705 ctx m h7 h14 h29 h62 h67 h81 h129 h138 h161 h182)

theorem t707 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h83 : W83 m) (h100 : W100 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six65 (r168 m) (Seeds.swap_first h29) (Seeds.swap_first h138) (Seeds.swap_last h182) h33 h129 (Seeds.swap_last h7) h100 h62)
    (fun h34 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t708 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h67 : W67 m) (h83 : W83 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t707 ctx m h0 h7 h14 h29 h62 h83 h100 h129 h138 h182)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t709 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h67 : W67 m) (h122 : W122 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t706 ctx m h0 h7 h14 h29 h62 h67 h81 h122 h129 h138 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t708 ctx m h0 h7 h14 h29 h62 h67 h83 h129 h138 h182)

theorem t710 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h62 : W62 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h122 => t709 ctx m h0 h7 h14 h29 h62 h67 h122 h129 h138 h182)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t711 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.six25 (r864 m) h129 h182 h138 h160 h121 h63)
    (fun h122 => Seeds.six66 (r2688 m) h160 h29 (Seeds.swap_last h122) (Seeds.swap_first h63) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t712 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t711 ctx m h7 h29 h63 h67 h129 h138 h160 h182)
    (fun h161 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)

theorem t713 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h83 : W83 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.six37 m h64 h14 h67 h33 h7 h0 h83)
    (fun h34 => Seeds.unit111 (r2131 m) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h29) (Seeds.swap_last h129) (Seeds.swap_last h83) (Seeds.swap_first h34))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t714 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h97 : W97 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t713 ctx m h0 h7 h14 h29 h64 h67 h83 h129)

theorem t715 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h121 : W121 m) (h129 : W129 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t714 ctx m h0 h7 h14 h29 h64 h67 h97 h129 h182)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six6 (r204 m) (Seeds.swap_first h100) h121 h0 h67 h64 (Seeds.swap_last h182) (Seeds.swap_first h29))
    (fun h101 => Seeds.unit6 (r1994 m) (Seeds.swap_last h182) h64 (Seeds.swap_first h101))

theorem t716 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h64 : W64 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t715 ctx m h0 h7 h14 h29 h64 h67 h121 h129 h182)
    (fun h122 => Seeds.unit52 m h0 h7 h64 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t717 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h67 : W67 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t710 ctx m h0 h7 h14 h29 h62 h67 h129 h138 h182)
    (fun h63 => t712 ctx m h7 h14 h29 h63 h67 h129 h138 h182)
    (fun h64 => t716 ctx m h0 h7 h14 h29 h64 h67 h129 h138 h182)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t718 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h34 : W34 m) (h71 : W71 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.five32 (r1760 m) h182 (Seeds.swap_last h71) (Seeds.swap_first h7) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.five36 (r2232 m) h71 h29 (Seeds.swap_first h182) h45 (Seeds.swap_last h138))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t719 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h71 : W71 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit66 (r175 m) (Seeds.swap_first h33) (Seeds.swap_first h138) (Seeds.swap_last h182) h71)
    (fun h34 => t718 ctx m h7 h29 h34 h71 h138 h182)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t720 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t703 ctx m h0 h7 h14 h29 h66 h129 h138 h182)
    (fun h67 => t717 ctx m h0 h7 h14 h29 h67 h129 h138 h182)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => t719 ctx m h0 h7 h14 h29 h71 h129 h138 h182)

theorem t721 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => t677 ctx m h0 h7 h14 h29 h127 h138 h182)
    (fun h128 => L66 ctx m h0 h7 h29 h128 h138)
    (fun h129 => t720 ctx m h0 h7 h14 h29 h129 h138 h182)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t722 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h121 : W121 m) (h138 : W138 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => L66 ctx m h0 h7 h29 h128 h138)
    (fun h129 => Seeds.six25 (r864 m) h129 h182 h138 h160 h121 h63)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit72 (r2849 m) h182 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_first h138) (Seeds.swap_last h29) (Seeds.swap_last h131))

theorem t723 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h45 : W45 m) (h63 : W63 m) (h101 : W101 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t722 ctx m h0 h7 h29 h45 h63 h121 h138 h160 h182)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t724 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h101 : W101 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t723 ctx m h0 h7 h29 h45 h63 h101 h121 h138 h182)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t725 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h66 : W66 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.five21 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96))
    (fun h97 => ctx.cL3 (r1980 m) h182 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r1970 m) h182 h63 (Seeds.swap_first h100))
    (fun h101 => t724 ctx m h0 h7 h16 h29 h63 h101 h121 h138 h182)

theorem t726 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h63 : W63 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => L66 ctx m h0 h7 h29 h128 h138)
    (fun h129 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t727 (ctx : Inputs G) (m : Model G) (h29 : W29 m) (h35 : W35 m) (h63 : W63 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => ctx.cL20 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit66 (r79 m) (Seeds.swap_first h63) (Seeds.swap_last h138) (Seeds.swap_last h157) h29)
    (fun h158 => Seeds.unit6 (r920 m) (Seeds.swap_last h138) h158 h182)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r3432 m) (Seeds.swap_last h161) (Seeds.swap_first h29) (Seeds.swap_first h35))

theorem t728 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h29 : W29 m) (h63 : W63 m) (h67 : W67 m) (h121 : W121 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.five35 (r1832 m) (Seeds.swap_first h138) (Seeds.swap_last h63) (Seeds.swap_last h16) (Seeds.swap_first h67) (Seeds.swap_first h32))
    (fun h33 => t726 ctx m h0 h7 h29 h33 h63 h121 h138 h182)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t727 ctx m h29 h35 h63 h138 h182)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L66 ctx, t721 ctx, t725 ctx, t728 ctx⟩

end SevenDirections.Checked.B8
