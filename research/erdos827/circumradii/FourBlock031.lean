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
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 32. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B31

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL15 : ∀ m : Model G, W0 m → W8 m → W125 m → W128 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL189 : ∀ m : Model G, W0 m → W7 m → W14 m → W45 m → W97 m → W121 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL21 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W46 m → W122 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL192 : ∀ m : Model G, W0 m → W7 m → W16 m → W63 m → W122 m → W160 m → False
  cL34 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W125 m → W143 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL296 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W64 m → W156 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  ct2484 : ∀ m : Model G, W0 m → W7 m → W26 m → W31 m → W42 m → W61 m → W66 m → W100 m → W120 m → W131 m → W158 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL164 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → W158 m → False
  cL61 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W129 m → W139 m → False
  cL139 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W82 m → W138 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  ct2563 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W64 m → W120 m → W127 m → W159 m → False

theorem t2485 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h69 : W69 m) (h83 : W83 m) (h100 : W100 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit6 (r1152 m) (Seeds.swap_last h139) h16 h83)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit80 (r2445 m) h158 (Seeds.swap_last (Seeds.swap_first h26)) h141 (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h142 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem t2486 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL242 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h79) (Seeds.swap_first h69))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => ctx.cL242 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h100 (Seeds.swap_last h42) h81)
    (fun h82 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h83 => t2485 ctx m h0 h16 h26 h69 h83 h100 h120 h158)

theorem t2487 (ctx : Inputs G) (m : Model G) (h17 : W17 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL8 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h181 => ctx.cL20 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h182 => Seeds.six18 (r3902 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h61) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h120) (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h131)))
    (fun h183 => ctx.cL254 (r3992 m) (Seeds.swap_first h131) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h17)) h120)
    (fun h184 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t2488 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h158 : W158 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r2 m) h0 h14 h131)
    (fun h15 => Seeds.five2 (r32 m) h31 h42 h15 (Seeds.swap_first h69))
    (fun h16 => t2486 ctx m h0 h7 h16 h26 h31 h42 h61 h69 h100 h120 h158)
    (fun h17 => t2487 ctx m h17 h31 h42 h61 h69 h100 h120 h131 h158)

theorem t2489 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) (h131 : W131 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => ctx.ct2484 m h0 h7 h26 h31 h42 h61 h66 h100 h120 h131 h158)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t2488 ctx m h0 h7 h26 h31 h42 h61 h69 h100 h120 h131 h158)
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t2490 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => t2489 ctx m h0 h7 h26 h31 h42 h61 h100 h120 h131 h158)

theorem t2491 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2490 ctx m h0 h7 h26 h31 h42 h61 h100 h120 h158)
    (fun h32 => ctx.cL15 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26) h120)
    (fun h33 => Seeds.six5 (r158 m) (Seeds.swap_first h120) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42) h0 h61)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2492 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t2491 ctx m h0 h7 h26 h42 h61 h100 h120 h158)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h45 => ctx.cL34 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_first h45) (Seeds.swap_first h120) h158)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL213 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 h47 (Seeds.swap_first h120) h158)

theorem t2493 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => ctx.cL15 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26) h120)
    (fun h33 => Seeds.six5 (r158 m) (Seeds.swap_first h120) (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h42) h0 h61)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)

theorem t2494 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.six1 (r422 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h61) h42 h66 (Seeds.swap_last h0))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => t2493 ctx m h0 h7 h26 h42 h61 h101 h120 h129 h158)
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => Seeds.unit78 (r4937 m) (Seeds.swap_last h26) (Seeds.swap_last h66) (Seeds.swap_last h42) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_first h120) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t2495 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.six1 (r300 m) (Seeds.swap_last (Seeds.swap_first h141)) h120 (Seeds.swap_last h26) h66 h42 (Seeds.swap_last h7))
    (fun h142 => Seeds.unit6 (r1952 m) h142 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h143 => t2494 ctx m h0 h7 h26 h42 h61 h66 h101 h120 h143 h158)

theorem t2496 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h80 : W80 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.six1 (r422 m) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h61) h42 h66 (Seeds.swap_last h0))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.five6 (r1712 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h61) (Seeds.swap_first h80) h158)
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => Seeds.unit60 (r1383 m) h131 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t2497 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h66 : W66 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2495 ctx m h0 h7 h26 h42 h61 h66 h79 h101 h120 h158)
    (fun h80 => t2496 ctx m h0 h42 h61 h66 h80 h120 h158)
    (fun h81 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h82 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2498 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL8 (r2460 m) (Seeds.swap_first h180) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h181 => ctx.cL20 (r1862 m) h181 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h182 => ctx.cL34 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h101 (Seeds.swap_first h69) (Seeds.swap_last h120) (Seeds.swap_last h182))
    (fun h183 => Seeds.unit6 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h79) (Seeds.swap_last h183))
    (fun h184 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t2499 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h69 : W69 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2498 ctx m h26 h61 h69 h79 h101 h120 h158)
    (fun h80 => Seeds.five6 (r2408 m) (Seeds.swap_first h61) (Seeds.swap_first h69) (Seeds.swap_first h120) (Seeds.swap_first h158) h80)
    (fun h81 => ctx.cL20 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h82 => Seeds.unit60 (r633 m) h82 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2500 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h42 : W42 m) (h61 : W61 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => t2497 ctx m h0 h7 h26 h42 h61 h66 h101 h120 h158)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => t2499 ctx m h7 h26 h61 h69 h101 h120 h158)
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => ctx.cL47 (r62 m) h42 h26 h7 (Seeds.swap_first h71) (Seeds.swap_last h158))

theorem t2501 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h128 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h131 => Seeds.five35 (r2414 m) (Seeds.swap_first h61) (Seeds.swap_last h131) (Seeds.swap_last h26) (Seeds.swap_first h158) (Seeds.swap_first h45))

theorem t2502 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h45 : W45 m) (h61 : W61 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2501 ctx m h7 h26 h31 h45 h61 h120 h158)
    (fun h32 => ctx.cL15 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26) h120)
    (fun h33 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => Seeds.five13 (r2198 m) (Seeds.swap_first h61) h35 (Seeds.swap_last h26) (Seeds.swap_first h158) (Seeds.swap_first h45))

theorem t2503 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h101 : W101 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t2500 ctx m h0 h7 h26 h42 h61 h101 h120 h158)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.five0 (r1976 m) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_first h158) (Seeds.swap_first h44))
    (fun h45 => t2502 ctx m h0 h7 h26 h45 h61 h101 h120 h158)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t2504 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit82 (r5004 m) (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h61) (Seeds.swap_first h120) (Seeds.swap_first h7) (Seeds.swap_last h99))
    (fun h100 => t2492 ctx m h0 h7 h26 h61 h100 h120 h158)
    (fun h101 => t2503 ctx m h0 h7 h26 h61 h101 h120 h158)

theorem L164 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h120 : W120 m) (h158 : W158 m) : False :=
  t2504 ctx m h0 h7 h26 h61 h120 h158

theorem t2505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => ctx.cL296 (r1718 m) h129 (Seeds.swap_first h120) h181 (Seeds.swap_first h61) h139 (Seeds.swap_last h100))
    (fun h182 => L164 ctx (r126 m) h7 h0 h61 h26 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h182))
    (fun h183 => ctx.cL20 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 h139)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL243 (r3420 m) h185 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h120)) h0)

theorem t2506 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h100 : W100 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t2505 ctx m h0 h7 h26 h61 h81 h100 h120 h129 h139)
    (fun h82 => Seeds.five17 (r726 m) (Seeds.swap_first h0) (Seeds.swap_last h120) h61 h82 h100)
    (fun h83 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)

theorem t2507 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL296 (r1118 m) h139 (Seeds.swap_last h120) h156 (Seeds.swap_first h26) h129 (Seeds.swap_last h101))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => L164 ctx m h0 h7 h26 h61 h120 h158)
    (fun h159 => ctx.cL20 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129)
    (fun h160 => ctx.cL243 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h101)) h120 h7)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2508 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h101 : W101 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => t2507 ctx m h0 h7 h26 h33 h61 h101 h120 h129 h139)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)

theorem t2509 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h120 : W120 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL243 (r896 m) (Seeds.swap_last h120) h139 h129 (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => t2506 ctx m h0 h7 h26 h61 h100 h120 h129 h139)
    (fun h101 => t2508 ctx m h0 h7 h26 h61 h101 h120 h129 h139)

theorem t2510 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h70 : W70 m) (h98 : W98 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit66 (r255 m) (Seeds.swap_first h83) h125 (Seeds.swap_first h129) (Seeds.swap_first h70))

theorem t2511 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h71 : W71 m) (h82 : W82 m) (h98 : W98 m) (h125 : W125 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => Seeds.five36 (r2478 m) (Seeds.swap_last h71) (Seeds.swap_last h125) (Seeds.swap_first h98) h139 (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => Seeds.unit66 (r993 m) (Seeds.swap_last h47) (Seeds.swap_last h71) (Seeds.swap_first h61) (Seeds.swap_first h26))

theorem t2512 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h71 : W71 m) (h98 : W98 m) (h125 : W125 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h82 => t2511 ctx m h7 h26 h61 h71 h82 h98 h125 h139)
    (fun h83 => Seeds.unit74 (r2157 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h26))

theorem t2513 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h98 : W98 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h181 : W181 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r542 m) h98 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t2510 ctx m h0 h7 h70 h98 h125 h129 h139 h181)
    (fun h71 => t2512 ctx m h0 h7 h26 h61 h71 h98 h125 h139 h181)

theorem t2514 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h35 : W35 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h125 : W125 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r2836 m) h98 (Seeds.swap_last (Seeds.swap_first h139)) h42 h125 h35)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => ctx.cL214 (r3194 m) (Seeds.swap_last (Seeds.swap_first h81)) h185 (Seeds.swap_first h139) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h35))
    (fun h47 => Seeds.unit74 (r1431 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h61))

theorem t2515 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h81 : W81 m) (h98 : W98 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit80 (r3619 m) (Seeds.swap_last h139) (Seeds.swap_last h129) h7 (Seeds.swap_first h185) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h34 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h35 => t2514 ctx m h26 h35 h61 h81 h98 h125 h139 h185)

theorem t2516 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h129 : W129 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h33 => Seeds.unit80 (r3619 m) (Seeds.swap_last h139) (Seeds.swap_last h129) h7 (Seeds.swap_first h185) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => ctx.cL278 (r4140 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h61)))

theorem t2517 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h98 : W98 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t2515 ctx m h0 h7 h26 h61 h81 h98 h125 h129 h139 h185)
    (fun h82 => t2516 ctx m h0 h7 h61 h82 h98 h129 h139 h185)
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h98 : W98 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => t2513 ctx m h0 h7 h26 h61 h98 h125 h129 h139 h181)
    (fun h182 => ctx.cL20 (r296 m) (Seeds.swap_last h61) h98 h182)
    (fun h183 => ctx.cL20 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 h139)
    (fun h184 => Seeds.unit6 (r536 m) h98 h61 (Seeds.swap_first h184))
    (fun h185 => t2517 ctx m h0 h7 h26 h61 h98 h125 h129 h139 h185)

theorem t2519 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h46 : W46 m) (h81 : W81 m) (h100 : W100 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => ctx.cL189 (r1158 m) (Seeds.swap_last h139) (Seeds.swap_last h46) h156 (Seeds.swap_first h26) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => ctx.cL20 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL247 (r4116 m) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h26) (Seeds.swap_last h7))

theorem t2520 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h66 : W66 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit59 (r1192 m) h66 (Seeds.swap_last h139) (Seeds.swap_first h129) (Seeds.swap_first h42) (Seeds.swap_first h125))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => t2519 ctx m h0 h7 h26 h46 h81 h100 h129 h139)
    (fun h47 => Seeds.five36 (r896 m) h139 (Seeds.swap_first h0) (Seeds.swap_last h47) (Seeds.swap_first h61) (Seeds.swap_last h100))

theorem t2521 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h68 : W68 m) (h81 : W81 m) (h100 : W100 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => ctx.cL192 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h26 (Seeds.swap_first h129) (Seeds.swap_last h68) h81)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t2522 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t2520 ctx m h0 h7 h26 h61 h66 h81 h100 h125 h129 h139 h182)
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => t2521 ctx m h0 h7 h26 h68 h81 h100 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t2523 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h81 : W81 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t2522 ctx m h0 h7 h26 h61 h81 h100 h125 h129 h139 h182)
    (fun h183 => ctx.cL20 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 h139)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL232 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) h100 (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h185))

theorem t2524 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h100 : W100 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit6 (r2648 m) h100 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => t2523 ctx m h0 h7 h26 h61 h81 h100 h125 h129 h139)
    (fun h82 => ctx.cL20 (r2216 m) (Seeds.swap_last (Seeds.swap_first h61)) h100 h82)
    (fun h83 => Seeds.unit59 (r356 m) (Seeds.swap_last h139) h61 (Seeds.swap_first h83) (Seeds.swap_last h0) h100)

theorem t2525 (ctx : Inputs G) (m : Model G) (h33 : W33 m) (h61 : W61 m) (h70 : W70 m) (h101 : W101 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit6 (r1874 m) (Seeds.swap_last h181) h70 h101)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => ctx.cL20 (r2480 m) (Seeds.swap_last (Seeds.swap_first h129)) h183 h139)
    (fun h184 => ctx.cL21 (r4020 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h61))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2526 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h42 : W42 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit59 (r1192 m) h66 (Seeds.swap_last h139) (Seeds.swap_first h129) (Seeds.swap_first h42) (Seeds.swap_first h125))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t2525 ctx m h33 h61 h70 h101 h129 h139)
    (fun h71 => Seeds.five36 (r1592 m) h129 (Seeds.swap_first h7) (Seeds.swap_last h71) (Seeds.swap_first h26) (Seeds.swap_last h101))

theorem t2527 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h44 : W44 m) (h61 : W61 m) (h101 : W101 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => ctx.cL192 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h61 (Seeds.swap_first h139) (Seeds.swap_last h44) h33)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t2528 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => t2526 ctx m h0 h7 h26 h33 h42 h61 h101 h125 h129 h139 h158)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t2527 ctx m h0 h7 h33 h44 h61 h101 h139)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t2529 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t2528 ctx m h0 h7 h26 h33 h61 h101 h125 h129 h139 h158)
    (fun h159 => ctx.cL20 (r3080 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h159) h129)
    (fun h160 => ctx.cL232 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) h101 (Seeds.swap_last h7) (Seeds.swap_first h33) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t2530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit6 (r3362 m) h101 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => t2529 ctx m h0 h7 h26 h33 h61 h101 h125 h129 h139)
    (fun h34 => Seeds.five2 (r48 m) h26 h0 h34 h101)
    (fun h35 => Seeds.unit59 (r474 m) (Seeds.swap_last h129) h26 (Seeds.swap_first h35) (Seeds.swap_last h7) h101)

theorem t2531 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h125 : W125 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t2518 ctx m h0 h7 h26 h61 h98 h125 h129 h139)
    (fun h99 => Seeds.unit107 (r2849 m) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h99) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h100 => t2524 ctx m h0 h7 h26 h61 h100 h125 h129 h139)
    (fun h101 => t2530 ctx m h0 h7 h26 h61 h101 h125 h129 h139)

theorem t2532 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => t2509 ctx m h0 h7 h26 h61 h120 h129 h139)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t2531 ctx m h0 h7 h26 h61 h125 h129 h139)

theorem L61 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h61 : W61 m) (h129 : W129 m) (h139 : W139 m) : False :=
  t2532 ctx m h0 h7 h26 h61 h129 h139

theorem t2533 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h63 : W63 m) (h66 : W66 m) (h82 : W82 m) : False :=
  branch21 m
    (fun h126 => ctx.cL24 (r126 m) h7 h0 h63 h82 (Seeds.swap_first h126))
    (fun h127 => ctx.cL163 (r3852 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h127) h63 h0)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => Seeds.six5 (r540 m) (Seeds.swap_last (Seeds.swap_first h130)) h14 (Seeds.swap_first h63) (Seeds.swap_last h7) (Seeds.swap_last h66) (Seeds.swap_last h31))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t2534 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h82 : W82 m) (h138 : W138 m) (h183 : W183 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2533 ctx m h0 h7 h14 h31 h63 h66 h82)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.five21 (r420 m) (Seeds.swap_last h26) (Seeds.swap_first h33) h66 (Seeds.swap_last (Seeds.swap_first h183)) h138)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t2535 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h82 : W82 m) (h100 : W100 m) (h138 : W138 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2533 ctx m h0 h7 h14 h31 h63 h66 h82)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit111 (r3538 m) h185 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h26) (Seeds.swap_first h138) (Seeds.swap_last h33))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t2536 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h82 : W82 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => t2534 ctx m h0 h7 h14 h26 h63 h66 h82 h138 h183)
    (fun h184 => Seeds.unit6 (r2690 m) h184 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h185 => t2535 ctx m h0 h7 h14 h26 h63 h66 h82 h100 h138 h185)

theorem t2537 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h82 : W82 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => Seeds.unit72 (r682 m) h82 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h138) h26 (Seeds.swap_last h14))
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => Seeds.six17 (r1802 m) (Seeds.swap_first h138) (Seeds.swap_first h159) (Seeds.swap_last h63) h0 h33 (Seeds.swap_first h26) h121)
    (fun h160 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h161 => Seeds.unit60 (r2047 m) (Seeds.swap_last h14) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t2538 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h67 : W67 m) (h82 : W82 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t2537 ctx m h0 h14 h26 h33 h63 h67 h82 h100 h121 h138)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t2539 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h121 : W121 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => t2536 ctx m h0 h7 h14 h26 h63 h66 h82 h100 h138)
    (fun h67 => t2538 ctx m h0 h7 h14 h26 h63 h67 h82 h100 h121 h138)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit6 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))

theorem t2540 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t2539 ctx m h0 h7 h14 h26 h63 h82 h100 h121 h138)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL231 (r126 m) h7 h0 (Seeds.swap_last h14) h63 h82 (Seeds.swap_last (Seeds.swap_first h125)))

theorem t2541 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.six39 (r2580 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h0) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h46 => ctx.cL14 (r366 m) h26 (Seeds.swap_last h7) h46 h82)
    (fun h47 => Seeds.unit61 (r2094 m) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h138) (Seeds.swap_last h47) (Seeds.swap_last h26))

theorem t2542 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h100 : W100 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2540 ctx m h0 h7 h14 h26 h63 h82 h100 h138)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => t2541 ctx m h0 h7 h16 h26 h82 h138)
    (fun h17 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))

theorem t2543 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL3 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_first h82))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => ctx.cL6 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_last h0))
    (fun h99 => ctx.cL20 (r2534 m) h99 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h100 => t2542 ctx m h0 h7 h26 h63 h82 h100 h138)
    (fun h101 => ctx.cL20 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem L139 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h82 : W82 m) (h138 : W138 m) : False :=
  t2543 ctx m h0 h7 h26 h63 h82 h138

theorem t2544 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h100 : W100 m) (h156 : W156 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL203 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) h100 (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h32 => ctx.cL115 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26) (Seeds.swap_first h63))
    (fun h33 => Seeds.unit0 (r968 m) h33 h156)
    (fun h34 => Seeds.five7 (r3660 m) (Seeds.swap_first h100) (Seeds.swap_first h34) (Seeds.swap_first h63) (Seeds.swap_last h0) (Seeds.swap_last h7))
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem L142 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h100 : W100 m) (h156 : W156 m) : False :=
  t2544 ctx m h0 h7 h26 h63 h100 h156

theorem t2545 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch7 m
    (fun h42 => ctx.cL276 (r1236 m) h140 (Seeds.swap_last h15) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.five2 (r920 m) h140 h120 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.six26 (r126 m) (Seeds.swap_first h15) h66 h0 h45 (Seeds.swap_first h159) h127)
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL277 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t2546 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL197 (r3756 m) (Seeds.swap_first h140) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h185) (Seeds.swap_first h7))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.five2 (r920 m) h140 h120 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit98 (r1853 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h140) h17 h185 (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => ctx.cL277 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h63)))

theorem t2547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL121 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h159 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h15 => t2545 ctx m h0 h7 h15 h26 h63 h66 h79 h120 h127 h140 h159)
    (fun h16 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h17 => t2546 ctx m h0 h7 h17 h26 h34 h63 h120 h127 h140 h185)

theorem t2548 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h79 : W79 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2547 ctx m h0 h7 h26 h34 h63 h66 h79 h120 h127 h140 h159 h185)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.five21 (r3326 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2549 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2548 ctx m h0 h7 h26 h34 h63 h79 h120 h127 h140 h159 h185)
    (fun h80 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h81 => Seeds.unit100 (r3097 m) (Seeds.swap_last h7) h34 (Seeds.swap_first h81) h185 (Seeds.swap_first h0))
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2550 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit80 (r2587 m) (Seeds.swap_last h70) (Seeds.swap_last h0) (Seeds.swap_first h79) h35 (Seeds.swap_first h120) (Seeds.swap_last h159))
    (fun h80 => ctx.cL20 (r170 m) (Seeds.swap_last h7) h80 h140)
    (fun h81 => ctx.cL117 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h26) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t2551 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t2550 ctx m h0 h7 h26 h35 h63 h70 h120 h127 h140 h159 h185)
    (fun h71 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t2552 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t2549 ctx m h0 h7 h26 h34 h63 h120 h127 h140 h159 h185)
    (fun h35 => t2551 ctx m h0 h7 h26 h35 h63 h120 h127 h140 h159 h185)

theorem t2553 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => ctx.cL20 (r3422 m) h185 (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h140 => t2552 ctx m h0 h7 h26 h63 h120 h127 h140 h159 h185)
    (fun h141 => Seeds.unit52 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) h127 (Seeds.swap_first h159))
    (fun h142 => ctx.cL231 (r872 m) h120 h127 (Seeds.swap_first h0) h142 (Seeds.swap_first h7) h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2554 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h120 : W120 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => ctx.cL258 (r998 m) h127 h120 h157 (Seeds.swap_first h26) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h158 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h159 => t2553 ctx m h0 h7 h26 h63 h120 h127 h159 h185)
    (fun h160 => ctx.cL298 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_first h26) (Seeds.swap_first h7))
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t2555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t2554 ctx m h0 h7 h26 h63 h120 h127 h185)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL197 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L82 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h63 : W63 m) (h127 : W127 m) (h185 : W185 m) : False :=
  t2555 ctx m h0 h7 h26 h63 h127 h185

theorem t2556 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h26 : W26 m) (h64 : W64 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL300 (r126 m) h7 h0 (Seeds.swap_last h14) h64 (Seeds.swap_last (Seeds.swap_first h120)) h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL16 (r4040 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_first h182) h120 (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h183 => Seeds.unit100 (r2265 m) (Seeds.swap_last h64) (Seeds.swap_last h14) h183 (Seeds.swap_last h160) (Seeds.swap_last h7))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1131 m) h14 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h64)) h7)

theorem t2557 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.five21 (r1112 m) h139 h130 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h140 => Seeds.five32 (r1950 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h140) (Seeds.swap_last h64) (Seeds.swap_first h98) h26)
    (fun h141 => Seeds.unit66 (r2475 m) (Seeds.swap_last h26) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h0))
    (fun h142 => ctx.cL16 (r1616 m) (Seeds.swap_last (Seeds.swap_first h120)) h142 h160 (Seeds.swap_first h26))
    (fun h143 => ctx.cL243 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h0 (Seeds.swap_last h143) (Seeds.swap_last h160))

theorem t2558 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t2556 ctx m h0 h7 h14 h26 h64 h120 h160)
    (fun h15 => t2557 ctx m h0 h7 h15 h26 h64 h98 h120 h130 h160)
    (fun h16 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t2559 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h98 : W98 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL298 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_first h26) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => ctx.cL134 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h64) h160)
    (fun h130 => t2558 ctx m h0 h7 h26 h64 h98 h120 h130 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t2560 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h101 : W101 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => ctx.cL298 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h160 (Seeds.swap_first h26) (Seeds.swap_first h7))
    (fun h128 => Seeds.unit59 (r937 m) (Seeds.swap_first h101) h120 h26 h128 (Seeds.swap_first h7))
    (fun h129 => ctx.cL134 (r1592 m) (Seeds.swap_first h120) h129 (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h64) h160)
    (fun h130 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t2561 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h120 : W120 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL134 (r410 m) (Seeds.swap_last h26) h96 (Seeds.swap_first h64) (Seeds.swap_last h7) (Seeds.swap_last h0) (Seeds.swap_last h160))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t2559 ctx m h0 h7 h26 h64 h98 h120 h160)
    (fun h99 => ctx.cL298 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h160) (Seeds.swap_last h120) (Seeds.swap_last h7))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t2560 ctx m h0 h7 h26 h64 h101 h120 h160)

theorem L291 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h64 : W64 m) (h120 : W120 m) (h160 : W160 m) : False :=
  t2561 ctx m h0 h7 h26 h64 h120 h160

theorem t2562 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h71 : W71 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch30 m
    (fun h180 => ctx.cL298 (r2484 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h71) (Seeds.swap_first h127) (Seeds.swap_last h64) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => ctx.cL90 (r998 m) h127 h120 (Seeds.swap_last (Seeds.swap_first h0)) h159 (Seeds.swap_first h26) h182)
    (fun h183 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h184 => Seeds.unit0 (r2654 m) h71 (Seeds.swap_last h184))
    (fun h185 => Seeds.five40 (r156 m) h0 h64 h7 (Seeds.swap_first h34) (Seeds.swap_first h185))

theorem t2563 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h64 : W64 m) (h120 : W120 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch11 m
    (fun h66 => Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL11 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.six39 (r3734 m) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h69)) h7 (Seeds.swap_first h64) h26 (Seeds.swap_last h127))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => t2562 ctx m h0 h7 h26 h34 h64 h71 h120 h127 h159)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L164 ctx, L61 ctx, L139 ctx, L142 ctx, L82 ctx, L291 ctx, t2563 ctx⟩

end SevenDirections.Checked.B31
