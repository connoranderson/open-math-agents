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
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 61. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B60

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL2 : ∀ m : Model G, W0 m → W7 m → W25 m → W80 m → W124 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL179 : ∀ m : Model G, W0 m → W7 m → W46 m → W71 m → W122 m → False
  cL247 : ∀ m : Model G, W0 m → W7 m → W46 m → W122 m → W143 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  cL29 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W120 m → W142 m → False
  cL213 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W125 m → W143 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL311 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W98 m → W125 m → False
  cL240 : ∀ m : Model G, W0 m → W7 m → W28 m → W47 m → W141 m → W160 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL274 : ∀ m : Model G, W0 m → W7 m → W29 m → W81 m → W100 m → W140 m → False
  cL229 : ∀ m : Model G, W0 m → W7 m → W29 m → W83 m → W96 m → W124 m → False
  cL126 : ∀ m : Model G, W0 m → W7 m → W29 m → W124 m → W143 m → W158 m → False
  cL60 : ∀ m : Model G, W0 m → W7 m → W34 m → W138 m → W157 m → W185 m → False
  cL290 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W121 m → W141 m → False
  cL156 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W47 m → W65 m → W66 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL342 : ∀ m : Model G, W0 m → W7 m → W44 m → W139 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  ct4752 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W42 m → W66 m → W82 m → W130 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL659 : ∀ m : Model G, W0 m → W7 m → W16 m → W82 m → W160 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL324 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W142 m → False
  cL381 : ∀ m : Model G, W0 m → W7 m → W25 m → W47 m → W68 m → False
  cL518 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W142 m → False
  cL365 : ∀ m : Model G, W0 m → W7 m → W25 m → W81 m → W158 m → False
  cL505 : ∀ m : Model G, W0 m → W7 m → W25 m → W126 m → W142 m → False
  cL555 : ∀ m : Model G, W0 m → W7 m → W26 m → W34 m → W180 m → False
  cL547 : ∀ m : Model G, W0 m → W7 m → W26 m → W44 m → W71 m → False
  cL637 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W127 m → False
  cL473 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W181 m → False
  cL453 : ∀ m : Model G, W0 m → W7 m → W27 m → W82 m → W160 m → False
  cL597 : ∀ m : Model G, W0 m → W7 m → W28 m → W82 m → W184 m → False
  cL552 : ∀ m : Model G, W0 m → W7 m → W28 m → W99 m → W180 m → False
  cL530 : ∀ m : Model G, W0 m → W7 m → W28 m → W101 m → W138 m → False
  ct4826 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W31 m → W44 m → W128 m → W142 m → False
  ct4827 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W33 m → W44 m → W68 m → W120 m → W142 m → W184 m → False

theorem t4753 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five3 (r794 m) h7 h25 (Seeds.swap_first h160) (Seeds.swap_first h82))
    (fun h26 => ctx.cL165 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h66))
    (fun h27 => Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h28 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h29 => Seeds.unit92 (r2801 m) (Seeds.swap_first h31) (Seeds.swap_last h16) (Seeds.swap_last h45) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h29))

theorem t4754 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h120 : W120 m) (h130 : W130 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit72 (r2815 m) (Seeds.swap_last (Seeds.swap_first h0)) h82 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_first h31))
    (fun h181 => Seeds.six61 (r272 m) h82 (Seeds.swap_first h28) (Seeds.swap_last h160) (Seeds.swap_first h120) h47 (Seeds.swap_last h7) (Seeds.swap_first h139) h181 h66 h61 (Seeds.swap_last h0))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.five21 (r2600 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.six52 (r3894 m) (Seeds.swap_first h120) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h16)))

theorem t4755 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => t4754 ctx m h0 h7 h16 h28 h31 h47 h61 h66 h82 h120 h130 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL82 (r252 m) h31 (Seeds.swap_last h0) h66 h16 h160 h141)
    (fun h142 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t4756 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h61 : W61 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => t4755 ctx m h0 h7 h16 h28 h31 h47 h61 h66 h82 h120 h130 h160)
    (fun h121 => Seeds.five36 (r4134 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h121) (Seeds.swap_first h0))
    (fun h122 => ctx.cL143 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h47) h130 (Seeds.swap_first h31))
    (fun h123 => Seeds.unit60 (r627 m) h82 h123 (Seeds.swap_first h160))
    (fun h124 => ctx.cL11 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => Seeds.six60 (r272 m) (Seeds.swap_first h16) h82 (Seeds.swap_last h160) h66 (Seeds.swap_last h125) (Seeds.swap_last h0) h47)

theorem t4757 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t4756 ctx m h0 h7 h16 h28 h31 h47 h61 h66 h82 h130 h160)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL156 m h0 h7 h16 h31 h47 h65 h66)

theorem t4758 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h47 : W47 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => Seeds.five3 (r794 m) h7 h25 (Seeds.swap_first h160) (Seeds.swap_first h82))
    (fun h26 => ctx.cL290 (r2888 m) (Seeds.swap_first h26) h47 (Seeds.swap_last h7) (Seeds.swap_last h160) h31 h16)
    (fun h27 => Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160))
    (fun h28 => t4757 ctx m h0 h7 h16 h28 h31 h47 h66 h82 h130 h160)
    (fun h29 => Seeds.five20 (r3246 m) (Seeds.swap_first h29) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))

theorem t4759 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h130 : W130 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.ct4752 m h0 h7 h16 h31 h42 h66 h82 h130 h160)
    (fun h43 => ctx.cL20 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t4753 ctx m h0 h7 h16 h31 h45 h66 h82 h130 h160)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t4758 ctx m h0 h7 h16 h31 h47 h66 h82 h130 h160)

theorem t4760 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h66 : W66 m) (h82 : W82 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => ctx.cL14 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) h126 h66)
    (fun h127 => Seeds.five34 (r4140 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h127)) h0)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t4759 ctx m h0 h7 h16 h31 h66 h82 h130 h160)
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t4761 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h82 : W82 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => t4760 ctx m h0 h7 h16 h31 h66 h82 h160)
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4762 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h67 : W67 m) (h82 : W82 m) (h101 : W101 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL60 (r126 m) h7 h0 h82 (Seeds.swap_first h126) h180 h160)
    (fun h181 => ctx.cL342 (r1994 m) (Seeds.swap_last h82) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h160)))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => ctx.cL342 (r2720 m) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4763 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h67 : W67 m) (h82 : W82 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => ctx.cL276 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h97 (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h126))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => ctx.cL278 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h99 (Seeds.swap_last h0) h7 (Seeds.swap_first h126))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => t4762 ctx m h0 h7 h67 h82 h101 h126 h160)

theorem t4764 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h82 : W82 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t4763 ctx m h0 h7 h16 h32 h67 h82 h126 h160)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit83 (r623 m) (Seeds.swap_first h82) (Seeds.swap_first h160) h32 (Seeds.swap_last h0) h16 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4765 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h32 : W32 m) (h82 : W82 m) (h127 : W127 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.five34 (r4140 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h127)) h0)
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit83 (r623 m) (Seeds.swap_first h82) (Seeds.swap_first h160) h32 (Seeds.swap_last h0) h16 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t4766 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h82 : W82 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => t4764 ctx m h0 h7 h16 h32 h82 h126 h160)
    (fun h127 => t4765 ctx m h0 h16 h32 h82 h127 h160)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit83 (r1342 m) (Seeds.swap_first h160) (Seeds.swap_first h82) h16 (Seeds.swap_first h0) h32 h129)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t4767 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4761 ctx m h0 h7 h16 h31 h82 h160)
    (fun h32 => t4766 ctx m h0 h7 h16 h32 h82 h160)
    (fun h33 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem L659 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h82 : W82 m) (h160 : W160 m) : False :=
  t4767 ctx m h0 h7 h16 h82 h160

theorem t4768 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => ctx.cL329 (r804 m) (Seeds.swap_last (Seeds.swap_first h42)) h16 h7 (Seeds.swap_first h83))
    (fun h43 => ctx.cL329 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h44 => ctx.cL263 m h0 h7 h16 h44 h123)
    (fun h45 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem L360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h83 : W83 m) (h123 : W123 m) : False :=
  t4768 ctx m h0 h7 h16 h83 h123

theorem t4769 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h123 : W123 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => ctx.cL263 m h0 h7 h16 h44 h123)
    (fun h45 => ctx.cL329 (r3746 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h142) (Seeds.swap_last h45) (Seeds.swap_first h7))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem L324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h123 : W123 m) (h142 : W142 m) : False :=
  t4769 ctx m h0 h7 h16 h123 h142

theorem t4770 (ctx : Inputs G) (m : Model G) (h15 : W15 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h68 : W68 m) (h82 : W82 m) (h128 : W128 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => ctx.cL247 (r1254 m) (Seeds.swap_last h128) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => ctx.cL20 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))
    (fun h100 => Seeds.five0 (r1740 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t4771 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h68 : W68 m) (h128 : W128 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL247 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h68) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => ctx.cL20 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h15))
    (fun h82 => t4770 ctx m h15 h25 h33 h47 h68 h82 h128)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t4772 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h33 : W33 m) (h47 : W47 m) (h68 : W68 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t4771 ctx m h7 h15 h25 h33 h47 h68 h128)
    (fun h129 => Seeds.unit60 (r4269 m) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t4773 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h25 : W25 m) (h47 : W47 m) (h68 : W68 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t4772 ctx m h0 h7 h15 h25 h33 h47 h68)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => ctx.cL20 (r2168 m) (Seeds.swap_first h25) h35 h47)

theorem t4774 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h68 : W68 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t4773 ctx m h0 h7 h15 h25 h47 h68)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem L381 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h47 : W47 m) (h68 : W68 m) : False :=
  t4774 ctx m h0 h7 h25 h47 h68

theorem t4775 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h64 : W64 m) (h142 : W142 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) h0)
    (fun h123 => ctx.cL28 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last h142) h0)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L518 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h64 : W64 m) (h142 : W142 m) : False :=
  t4775 ctx m h0 h7 h25 h64 h142

theorem t4776 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h43 : W43 m) (h81 : W81 m) (h101 : W101 m) (h123 : W123 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL573 (r246 m) h25 h7 h158 h182)
    (fun h183 => ctx.cL229 (r2582 m) h183 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h138))
    (fun h184 => ctx.cL117 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) h138 (Seeds.swap_last h0))
    (fun h185 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))

theorem t4777 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h81 : W81 m) (h101 : W101 m) (h123 : W123 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t4776 ctx m h0 h7 h25 h35 h43 h81 h101 h123 h138 h158)
    (fun h44 => ctx.cL20 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h44) (Seeds.swap_first h25))
    (fun h45 => Seeds.unit6 (r890 m) h138 h45 h81)
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL213 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_first h25) h7)

theorem t4778 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h35 : W35 m) (h62 : W62 m) (h81 : W81 m) (h123 : W123 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r398 m) h62 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.five7 (r1992 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h35))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => t4777 ctx m h0 h7 h25 h35 h81 h101 h123 h138 h158)

theorem t4779 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h81 : W81 m) (h123 : W123 m) (h138 : W138 m) (h158 : W158 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.five36 (r288 m) (Seeds.swap_last h62) (Seeds.swap_last h32) (Seeds.swap_first h81) h158 h138)
    (fun h33 => Seeds.unit100 (r2508 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_first h33) h81)
    (fun h34 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h35 => t4778 ctx m h0 h7 h25 h35 h62 h81 h123 h138 h158)

theorem t4780 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h62 : W62 m) (h81 : W81 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t4779 ctx m h0 h7 h25 h62 h81 h123 h138 h158)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL36 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h142) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h143 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)

theorem t4781 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h123 : W123 m) (h139 : W139 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => ctx.cL329 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last h184) h66)
    (fun h67 => Seeds.six74 (r132 m) (Seeds.swap_first h184) h158 (Seeds.swap_last h42) h0 h67 h139 (Seeds.swap_last h97))
    (fun h68 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => ctx.cL179 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last h70) h158 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h71 => ctx.cL20 (r3134 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t4782 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h139 : W139 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r254 m) h25 (Seeds.swap_last h96))
    (fun h97 => t4781 ctx m h0 h7 h42 h65 h81 h97 h123 h139 h158 h184)
    (fun h98 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => ctx.cL286 (r1160 m) (Seeds.swap_last h139) (Seeds.swap_last h158) (Seeds.swap_first h42) h123 (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t4783 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h42 : W42 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => t4782 ctx m h0 h7 h25 h42 h65 h81 h123 h139 h158 h184)
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL36 (r3806 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h142) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h143 => Seeds.five35 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) h158 h7 (Seeds.swap_first h143) h81)

theorem t4784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h158 : W158 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => t4783 ctx m h0 h7 h25 h42 h65 h81 h123 h158 h184)
    (fun h43 => ctx.cL29 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) h0 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last h25))
    (fun h44 => ctx.cL20 (r3804 m) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_first h44) (Seeds.swap_first h25))
    (fun h45 => ctx.cL163 (r1154 m) (Seeds.swap_last h45) (Seeds.swap_last h158) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h46 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h47 => ctx.cL165 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h0)) h81 (Seeds.swap_last h47))

theorem t4785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => ctx.cL573 (r246 m) h25 h7 h158 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t4784 ctx m h0 h7 h25 h65 h81 h123 h158 h184)
    (fun h185 => Seeds.unit100 (r596 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h7) h0 (Seeds.swap_first h185))

theorem t4786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h81 : W81 m) (h123 : W123 m) (h158 : W158 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t4780 ctx m h0 h7 h25 h62 h81 h123 h158)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t4785 ctx m h0 h7 h25 h65 h81 h123 h158)

theorem t4787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h81 : W81 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => ctx.cL20 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h121 => ctx.cL20 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h25) (Seeds.swap_first h7))
    (fun h122 => ctx.cL160 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h122) (Seeds.swap_last h25) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h123 => t4786 ctx m h0 h7 h25 h81 h123 h158)
    (fun h124 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cL20 (r2550 m) h125 (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h81 : W81 m) (h158 : W158 m) : False :=
  t4787 ctx m h0 h7 h25 h81 h158

theorem t4788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h44 => L324 ctx (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h33) h7 h25)
    (fun h45 => ctx.cL342 (r1640 m) (Seeds.swap_last (Seeds.swap_first h126)) h142 (Seeds.swap_first h7) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h47 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))

theorem t4789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r300 m) (Seeds.swap_last h25) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h33 => t4788 ctx m h0 h7 h16 h25 h33 h126 h142)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.five3 (r2964 m) (Seeds.swap_last h25) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_first h35))

theorem t4790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h126 : W126 m) (h142 : W142 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h15 => Seeds.unit0 (r842 m) h15 h126)
    (fun h16 => t4789 ctx m h0 h7 h16 h25 h126 h142)
    (fun h17 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))

theorem L505 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h25 : W25 m) (h126 : W126 m) (h142 : W142 m) : False :=
  t4790 ctx m h0 h7 h25 h126 h142

theorem t4791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h121 : W121 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL240 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h121) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h131 => ctx.cL126 (r3990 m) (Seeds.swap_first h131) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h26) (Seeds.swap_last h65))

theorem t4792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.six66 (r1574 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h0) (Seeds.swap_first h7) h26)
    (fun h121 => t4791 ctx m h0 h26 h34 h65 h66 h121 h180)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit66 (r925 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h180) (Seeds.swap_first h125))

theorem t4793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h79 : W79 m) (h98 : W98 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL311 (r440 m) (Seeds.swap_last h79) (Seeds.swap_last h98) (Seeds.swap_last h61) (Seeds.swap_first h34) h0 h180)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.six24 (r1806 m) h64 (Seeds.swap_last h98) (Seeds.swap_first h79) h34 h0 (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h65 => t4792 ctx m h0 h7 h26 h34 h65 h66 h180)

theorem t4794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.six5 (r62 m) (Seeds.swap_last h120) (Seeds.swap_last h0) (Seeds.swap_first h81) (Seeds.swap_last h66) h7 h26)
    (fun h121 => t4791 ctx m h0 h26 h34 h65 h66 h121 h180)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit66 (r925 m) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h180) (Seeds.swap_first h125))

theorem t4795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h81 : W81 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL49 (r158 m) h66 h61 h0 h81 (Seeds.swap_last h26) (Seeds.swap_last h180))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t4794 ctx m h0 h7 h26 h34 h65 h66 h81 h180)

theorem t4796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h66 : W66 m) (h98 : W98 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4793 ctx m h0 h7 h26 h34 h66 h79 h98 h180)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t4795 ctx m h0 h7 h26 h34 h66 h81 h180)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL165 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h26)) h0)

theorem t4797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r878 m) h120 (Seeds.swap_last h156) (Seeds.swap_last h180))
    (fun h157 => ctx.cL143 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h157) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.six5 (r2402 m) h81 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h26) h159 (Seeds.swap_last h65) (Seeds.swap_first h67))
    (fun h160 => ctx.cL190 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h160) (Seeds.swap_last h0) (Seeds.swap_last h34))
    (fun h161 => ctx.cL20 (r3770 m) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_first h161) h26)

theorem t4798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h120 : W120 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => t4797 ctx m h0 h26 h34 h65 h67 h81 h98 h120 h130 h180)
    (fun h131 => ctx.cL126 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) (Seeds.swap_last h34) (Seeds.swap_last h131))

theorem t4799 (ctx : Inputs G) (m : Model G) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) (h180 : W180 m) : False :=
  branch7 m
    (fun h42 => ctx.cL134 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h34) (Seeds.swap_last h42) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit60 (r2788 m) h126 h45 h81)
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.five36 (r2928 m) (Seeds.swap_first h65) h47 (Seeds.swap_first h180) h34 h126)

theorem t4800 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h121 : W121 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => t4799 ctx m h26 h34 h65 h67 h81 h98 h126 h180)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1200 m) h34 h128)
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => ctx.cL240 (r1766 m) (Seeds.swap_last h180) (Seeds.swap_last h130) (Seeds.swap_first h121) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h131 => ctx.cL165 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h121)))

theorem t4801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => t4798 ctx m h0 h26 h34 h65 h67 h81 h98 h120 h180)
    (fun h121 => t4800 ctx m h0 h26 h34 h65 h67 h81 h98 h121 h180)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t4802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h180 : W180 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL2 (r542 m) h98 (Seeds.swap_last h67) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h180)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t4801 ctx m h0 h7 h26 h34 h65 h67 h81 h98 h180)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => ctx.cL165 (r4088 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h26)) h0)

theorem t4803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h67 : W67 m) (h98 : W98 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h64 => ctx.cL240 (r1740 m) h180 (Seeds.swap_last h64) (Seeds.swap_first h67) h0 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h65 => t4802 ctx m h0 h7 h26 h34 h65 h67 h98 h180)

theorem t4804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h98 : W98 m) (h180 : W180 m) : False :=
  branch11 m
    (fun h66 => t4796 ctx m h0 h7 h26 h34 h66 h98 h180)
    (fun h67 => t4803 ctx m h0 h7 h26 h34 h67 h98 h180)
    (fun h68 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h69 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.five34 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last h71) h34)

theorem t4805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t4804 ctx m h0 h7 h26 h34 h98 h180)
    (fun h99 => Seeds.unit66 (r1033 m) h7 (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h99) h26)
    (fun h100 => Seeds.five36 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) h180 h0 (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_first h34))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem L555 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h180 : W180 m) : False :=
  t4805 ctx m h0 h7 h26 h34 h180

theorem t4806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => ctx.cL70 (r24 m) (Seeds.swap_last h0) h26 h44 h71 h156)
    (fun h157 => ctx.cL197 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_first h44) (Seeds.swap_last h15) (Seeds.swap_last h157) (Seeds.swap_first h71) h26)
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => ctx.cL142 (r722 m) (Seeds.swap_first h0) h15 h34 h129 h159 (Seeds.swap_last h96))
    (fun h160 => ctx.cL20 (r368 m) h26 (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t4807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h96 : W96 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => ctx.cL163 (r126 m) h7 h0 h71 h142 h127)
    (fun h128 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))
    (fun h129 => t4806 ctx m h0 h15 h26 h34 h44 h71 h96 h129)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.unit0 (r2640 m) h71 h131)

theorem t4808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h44 : W44 m) (h71 : W71 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => t4807 ctx m h0 h7 h15 h26 h34 h44 h71 h96 h142)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => ctx.cL66 (r3614 m) (Seeds.swap_first h44) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h99)) h7 (Seeds.swap_last h0))
    (fun h100 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))
    (fun h101 => Seeds.five2 (r48 m) h26 h0 h34 h101)

theorem t4809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h71 : W71 m) (h142 : W142 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL247 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_first h44) (Seeds.swap_last h31))
    (fun h32 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h33 => ctx.cL20 (r2646 m) h71 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h15)))
    (fun h34 => t4808 ctx m h0 h7 h15 h26 h34 h44 h71 h142)
    (fun h35 => Seeds.unit0 (r2670 m) (Seeds.swap_last h35) (Seeds.swap_last h71))

theorem t4810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h44 : W44 m) (h71 : W71 m) : False :=
  branch23 m
    (fun h138 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h139 => ctx.cL342 m h0 h7 h44 h139)
    (fun h140 => ctx.cL20 (r3798 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_first h44) (Seeds.swap_first h7))
    (fun h141 => ctx.cL20 (r1836 m) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h142 => t4809 ctx m h0 h7 h15 h26 h44 h71 h142)
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t4811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h71 : W71 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h15 => t4810 ctx m h0 h7 h15 h26 h44 h71)
    (fun h16 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)
    (fun h17 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))

theorem L547 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h44 : W44 m) (h71 : W71 m) : False :=
  t4811 ctx m h0 h7 h26 h44 h71

theorem t4812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h100 : W100 m) (h125 : W125 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => ctx.cL197 (r2234 m) (Seeds.swap_last (Seeds.swap_first h31)) h100 h66 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_first h47))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL49 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h7 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h70 => Seeds.five21 (r3840 m) (Seeds.swap_first h70) (Seeds.swap_last h31) (Seeds.swap_first h47) (Seeds.swap_first h7) (Seeds.swap_last h125))
    (fun h71 => Seeds.unit0 (r2700 m) (Seeds.swap_last h71) (Seeds.swap_last h100))

theorem t4813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h125 : W125 m) (h127 : W127 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five32 (r440 m) (Seeds.swap_last h98) h47 h0 (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h99 => L555 ctx (r2930 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h99) h47 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h100 => t4812 ctx m h0 h7 h26 h31 h47 h100 h125 h127)
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t4814 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t4813 ctx m h0 h7 h26 h31 h47 h125 h127)

theorem t4815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h127 : W127 m) : False :=
  branch11 m
    (fun h66 => ctx.cL258 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h0)) h26 (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL20 (r1206 m) h34 (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h69)))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit82 (r4813 m) h34 h15 (Seeds.swap_last h0) h71 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h7))

theorem t4816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h120 : W120 m) (h127 : W127 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL300 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h0)) h120)
    (fun h15 => t4815 ctx m h0 h7 h15 h26 h34 h47 h127)
    (fun h16 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t4817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h34 : W34 m) (h47 : W47 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => t4816 ctx m h0 h7 h26 h34 h47 h120 h127)
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit66 (r279 m) (Seeds.swap_first h47) (Seeds.swap_last h125) (Seeds.swap_first h127) (Seeds.swap_first h34))

theorem t4818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h127 : W127 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4814 ctx m h0 h7 h26 h31 h47 h127)
    (fun h32 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h33 => Seeds.unit0 (r962 m) h33 h127)
    (fun h34 => t4817 ctx m h0 h7 h26 h34 h47 h127)
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem L637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h47 : W47 m) (h127 : W127 m) : False :=
  t4818 ctx m h0 h7 h26 h47 h127

theorem t4819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h68 : W68 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => ctx.cL119 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 (Seeds.swap_last h128) h181)
    (fun h129 => ctx.cL342 (r126 m) h7 h0 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h68 : W68 m) (h181 : W181 m) : False :=
  t4819 ctx m h0 h7 h27 h68 h181

theorem L453 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h82 : W82 m) (h160 : W160 m) : False :=
  Seeds.five40 (r60 m) h7 h27 h0 (Seeds.swap_first h82) (Seeds.swap_first h160)

theorem t4820 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h184 : W184 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five2 (r1514 m) h82 (Seeds.swap_first h7) h61 (Seeds.swap_first h184))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit6 (r2690 m) h184 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit92 (r2826 m) (Seeds.swap_last h65) (Seeds.swap_first h7) h82 (Seeds.swap_last h28) (Seeds.swap_last h0) h184)

theorem L597 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h82 : W82 m) (h184 : W184 m) : False :=
  t4820 ctx m h0 h7 h28 h82 h184

theorem L552 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h99 : W99 m) (h180 : W180 m) : False :=
  Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7)

theorem t4821 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h31 : W31 m) (h43 : W43 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL573 (r374 m) h43 h31 h138 (Seeds.swap_first h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h183 => Seeds.unit60 (r2099 m) h183 (Seeds.swap_first h31) (Seeds.swap_first h43))
    (fun h184 => ctx.cL117 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h184)) h138 (Seeds.swap_last h0))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t4822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h81 : W81 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t4821 ctx m h0 h7 h31 h43 h81 h101 h138)
    (fun h32 => Seeds.five2 (r72 m) h32 h0 h28 (Seeds.swap_first h101))
    (fun h33 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h34 => ctx.cL24 m h0 h7 h28 h34 h138)
    (fun h35 => ctx.cL20 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t4823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => ctx.cL163 (r4094 m) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h28) (Seeds.swap_last h7))
    (fun h81 => t4822 ctx m h0 h7 h28 h43 h81 h101 h138)
    (fun h82 => Seeds.five7 (r3686 m) (Seeds.swap_first h101) (Seeds.swap_first h82) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0))
    (fun h83 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t4824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h101 : W101 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t4823 ctx m h0 h7 h28 h43 h101 h138)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit6 (r1284 m) (Seeds.swap_last h46) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h47 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem L530 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h101 : W101 m) (h138 : W138 m) : False :=
  t4824 ctx m h0 h7 h28 h101 h138

theorem t4825 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h79 : W79 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.five35 (r4142 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_first h0))
    (fun h101 => Seeds.five35 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h15) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h7))

theorem t4826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h31 : W31 m) (h44 : W44 m) (h128 : W128 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t4825 ctx m h0 h7 h15 h29 h31 h44 h79 h128 h142)
    (fun h80 => Seeds.unit0 (r482 m) h44 h80)
    (fun h81 => L365 ctx (r1872 m) (Seeds.swap_last h81) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h128) (Seeds.swap_first h29))
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => ctx.cL274 (r1230 m) h128 (Seeds.swap_last h15) (Seeds.swap_first h31) (Seeds.swap_first h7) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t4827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h33 : W33 m) (h44 : W44 m) (h68 : W68 m) (h120 : W120 m) (h142 : W142 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => Seeds.six43 (r1634 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h68) (Seeds.swap_first h184) h142 (Seeds.swap_first h0) (Seeds.swap_first h44) (Seeds.swap_last h96))
    (fun h97 => ctx.cL160 (r1956 m) h142 (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h68) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h98 => Seeds.unit0 (r488 m) h44 h98)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h101 => ctx.cL160 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h68 h33 h101)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L659 ctx, L360 ctx, L324 ctx, L381 ctx, L518 ctx, L365 ctx, L505 ctx, L555 ctx, L547 ctx, L637 ctx, L473 ctx, L453 ctx, L597 ctx, L552 ctx, L530 ctx, t4826 ctx, t4827 ctx⟩

end SevenDirections.Checked.B60
