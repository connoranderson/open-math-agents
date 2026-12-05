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
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 8. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B7

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL10 : ∀ m : Model G, W0 m → W8 m → W17 m → W125 m → W160 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  ct554 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W65 m → W68 m → W123 m → W128 m → False
  ct566 : ∀ m : Model G, W0 m → W7 m → W17 m → W28 m → W65 m → W68 m → W123 m → W128 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL88 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  ct631 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W31 m → W128 m → W138 m → False
  ct632 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W68 m → W96 m → W128 m → W138 m → False
  ct638 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W43 m → W68 m → W128 m → W138 m → False
  ct642 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W46 m → W68 m → W79 m → W128 m → W138 m → False
  ct645 : ∀ m : Model G, W0 m → W7 m → W17 m → W29 m → W33 m → W46 m → W68 m → W97 m → W128 m → W138 m → W161 m → False

theorem t567 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h68 : W68 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => ctx.ct554 m h0 h7 h15 h28 h65 h68 h123 h128)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => ctx.ct566 m h0 h7 h17 h28 h65 h68 h123 h128)

theorem t568 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t567 ctx m h0 h7 h28 h65 h68 h123 h128)

theorem t569 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h123 : W123 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL20 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t568 ctx m h0 h7 h28 h68 h123 h128)
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L88 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h68 : W68 m) (h123 : W123 m) : False :=
  t569 ctx m h0 h7 h28 h68 h123

theorem t570 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => L88 ctx (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h71) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L89 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h71 : W71 m) (h123 : W123 m) : False :=
  t570 ctx m h0 h7 h28 h71 h123

theorem t571 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) (h181 : W181 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r992 m) h127 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.five13 (r4080 m) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h127) (Seeds.swap_last h123))
    (fun h159 => Seeds.unit59 (r2616 m) h17 h159 (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h97))
    (fun h160 => ctx.cL44 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h161 => Seeds.five0 (r374 m) h32 (Seeds.swap_last h66) h161 (Seeds.swap_last (Seeds.swap_first h181)))

theorem t572 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h127 : W127 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h15 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h16 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h17 => t571 ctx m h7 h17 h28 h32 h65 h66 h83 h97 h123 h127 h181)

theorem t573 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t572 ctx m h0 h7 h28 h32 h65 h66 h83 h97 h123 h127 h181)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit6 (r192 m) (Seeds.swap_last h66) h32 h130)
    (fun h131 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t574 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h130 : W130 m) (h181 : W181 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.six26 (r3852 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h97) (Seeds.swap_first h28) h0)
    (fun h15 => Seeds.six86 (r3638 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_first h65) (Seeds.swap_last h181) (Seeds.swap_last h123) (Seeds.swap_last h7) h0)
    (fun h16 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))
    (fun h17 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))

theorem t575 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t574 ctx m h0 h7 h28 h65 h66 h83 h97 h123 h130 h181)
    (fun h131 => Seeds.unit60 (r1369 m) h131 h65 (Seeds.swap_first h83))

theorem t576 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h97 : W97 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => t573 ctx m h0 h7 h28 h32 h65 h66 h83 h97 h123 h181)
    (fun h33 => t575 ctx m h0 h7 h28 h33 h65 h66 h83 h97 h123 h181)
    (fun h34 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => Seeds.unit60 (r1375 m) (Seeds.swap_last h35) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))

theorem t577 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t576 ctx m h0 h7 h28 h65 h66 h83 h97 h123 h181)
    (fun h98 => ctx.cL20 (r542 m) h98 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t578 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit52 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) h83 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h66))
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2724 m) (Seeds.swap_last h100) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t579 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h66 : W66 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => t577 ctx m h0 h7 h28 h65 h66 h83 h123 h181)
    (fun h182 => t578 ctx m h7 h65 h66 h83 h123 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit6 (r2714 m) (Seeds.swap_last h184) h65 (Seeds.swap_first h83))
    (fun h185 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t580 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h65 : W65 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch11 m
    (fun h66 => t579 ctx m h0 h7 h28 h65 h66 h83 h123)
    (fun h67 => ctx.cL20 (r2198 m) (Seeds.swap_first h67) h65 (Seeds.swap_first h83))
    (fun h68 => L88 ctx m h0 h7 h28 h68 h123)
    (fun h69 => ctx.cL20 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h83)))
    (fun h70 => ctx.cL20 (r3848 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h65))
    (fun h71 => L89 ctx m h0 h7 h28 h71 h123)

theorem t581 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t580 ctx m h0 h7 h28 h65 h83 h123)

theorem L145 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h83 : W83 m) (h123 : W123 m) : False :=
  t581 ctx m h0 h7 h28 h83 h123

theorem t582 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h128 : W128 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => L145 ctx (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L115 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h128 : W128 m) : False :=
  t582 ctx m h0 h7 h28 h123 h128

theorem t583 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL44 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h7)))

theorem L128 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h123 : W123 m) (h160 : W160 m) : False :=
  t583 ctx m h0 h7 h28 h123 h160

theorem t584 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h29 : W29 m) (h43 : W43 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit100 (r100 m) h17 h121 h68 (Seeds.swap_last h96) (Seeds.swap_last h138))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.six5 (r4158 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h83) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.five7 (r3968 m) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h0) h29 (Seeds.swap_first h121))

theorem t585 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h43 : W43 m) (h64 : W64 m) (h68 : W68 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t584 ctx m h0 h17 h29 h43 h64 h68 h83 h121 h129 h138 h182)

theorem t586 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h64 : W64 m) (h68 : W68 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t585 ctx m h0 h7 h17 h29 h43 h64 h68 h121 h129 h138 h182)
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => L89 ctx (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_last h45) h0)
    (fun h46 => Seeds.six5 (r1560 m) h46 (Seeds.swap_first h138) h68 h182 (Seeds.swap_last h17) (Seeds.swap_first h7))
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t587 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t586 ctx m h0 h7 h17 h29 h64 h68 h121 h129 h138 h182)
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.five0 (r1286 m) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h185 => ctx.cL44 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_first h185) h0)

theorem t588 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h64 => t587 ctx m h0 h7 h17 h29 h33 h64 h68 h121 h129 h138)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t589 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h46 : W46 m) (h61 : W61 m) (h68 : W68 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.six5 (r1560 m) h46 (Seeds.swap_first h138) h68 h182 (Seeds.swap_last h17) (Seeds.swap_first h7))
    (fun h183 => Seeds.five32 (r1728 m) (Seeds.swap_last h124) h183 h17 (Seeds.swap_first h33) (Seeds.swap_last h46))
    (fun h184 => Seeds.unit6 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL44 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_first h185) h0)

theorem t590 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h61 : W61 m) (h68 : W68 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => ctx.cL24 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_last h68) h43)
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => L89 ctx (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_last h45) h0)
    (fun h46 => t589 ctx m h0 h7 h17 h33 h46 h61 h68 h124 h129 h138)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t591 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t590 ctx m h0 h7 h17 h29 h33 h61 h68 h124 h129 h138)
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.six66 (r2580 m) h29 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t592 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t588 ctx m h0 h7 h17 h29 h33 h68 h121 h129 h138)
    (fun h122 => ctx.cL263 (r126 m) h7 h0 h17 h68 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t591 ctx m h0 h7 h17 h29 h33 h68 h124 h129 h138)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t593 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h68 : W68 m) (h81 : W81 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => ctx.cL14 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL44 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_first h185) h0)

theorem t594 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h81 : W81 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r729 m) h161 h68 h61 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.unit107 (r2106 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h161)) h17 h63 h139)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t595 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h81 : W81 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t593 ctx m h0 h7 h17 h33 h68 h81 h129 h139 h160)
    (fun h161 => t594 ctx m h0 h7 h17 h29 h33 h68 h81 h139 h161)

theorem t596 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r157 m) (Seeds.swap_first h46) (Seeds.swap_first h120) h181 (Seeds.swap_first h83))
    (fun h121 => Seeds.six5 (r2648 m) (Seeds.swap_first h46) (Seeds.swap_last h160) (Seeds.swap_last h0) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h122 => ctx.cL263 (r126 m) h7 h0 h17 h68 h122)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t597 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h63 : W63 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.six71 (r2220 m) h29 (Seeds.swap_first h63) (Seeds.swap_last h68) (Seeds.swap_last h43) (Seeds.swap_last h160) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h0) (Seeds.swap_first h181))
    (fun h44 => Seeds.unit6 (r1932 m) h17 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => L89 ctx (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_last h45) h0)
    (fun h46 => t596 ctx m h0 h7 h17 h29 h33 h46 h68 h83 h96 h160 h181)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t598 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h96 : W96 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => t597 ctx m h0 h7 h17 h29 h33 h63 h68 h83 h96 h129 h139 h160 h181)
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t599 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) (h181 : W181 m) : False :=
  branch16 m
    (fun h96 => t598 ctx m h0 h7 h17 h29 h33 h68 h83 h96 h129 h139 h160 h181)
    (fun h97 => Seeds.unit74 (r2846 m) (Seeds.swap_first h97) (Seeds.swap_last h68) (Seeds.swap_first h181) (Seeds.swap_last h17))
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t600 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => t599 ctx m h0 h7 h17 h29 h33 h68 h83 h129 h139 h160 h181)
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => ctx.cL14 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL44 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_first h185) h0)

theorem t601 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.six70 (r3126 m) (Seeds.swap_last h83) (Seeds.swap_first h64) h17 h129 (Seeds.swap_last h182) (Seeds.swap_last h161) (Seeds.swap_first h29))
    (fun h183 => ctx.cL14 (r1944 m) (Seeds.swap_last h17) (Seeds.swap_last h129) h139 h183)
    (fun h184 => Seeds.six35 (r1638 m) (Seeds.swap_last h64) h139 (Seeds.swap_last h33) (Seeds.swap_first h161) (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h184))
    (fun h185 => ctx.cL44 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_first h185) h0)

theorem t602 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r729 m) h161 h68 h61 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.unit107 (r2106 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h161)) h17 h63 h139)
    (fun h64 => t601 ctx m h0 h17 h29 h33 h64 h68 h83 h129 h139 h161)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t603 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t600 ctx m h0 h7 h17 h29 h33 h68 h83 h129 h139 h160)
    (fun h161 => t602 ctx m h0 h7 h17 h29 h33 h68 h83 h129 h139 h161)

theorem t604 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h129 : W129 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => t595 ctx m h0 h7 h17 h29 h33 h68 h81 h129 h139)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t603 ctx m h0 h7 h17 h29 h33 h68 h83 h129 h139)

theorem t605 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => t592 ctx m h0 h7 h17 h29 h33 h68 h129 h138)
    (fun h139 => t604 ctx m h0 h7 h17 h29 h33 h68 h129 h139)
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => Seeds.unit60 (r667 m) h29 (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => Seeds.unit0 (r1932 m) h17 (Seeds.swap_last h142))
    (fun h143 => Seeds.five21 (r3624 m) (Seeds.swap_first h68) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h143)) h7 h29)

theorem t606 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h68 : W68 m) (h129 : W129 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t605 ctx m h0 h7 h17 h29 h33 h68 h129)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => L115 ctx (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h0) h29)

theorem t607 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h129 : W129 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => L145 ctx (r852 m) h15 (Seeds.swap_first h0) h129 (Seeds.swap_last h29) h68)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => t606 ctx m h0 h7 h17 h29 h68 h129)

theorem L152 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h129 : W129 m) : False :=
  t607 ctx m h0 h7 h29 h68 h129

theorem t608 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h100 : W100 m) (h128 : W128 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => Seeds.unit82 (r4560 m) h29 h100 h31 h45 h156 h68)
    (fun h69 => Seeds.unit60 (r641 m) h69 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t609 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h100 : W100 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => t608 ctx m h0 h29 h31 h45 h100 h128 h138 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL10 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h31)) h124 (Seeds.swap_first h7))

theorem t610 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h68 : W68 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.six17 (r1872 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h29) h180 (Seeds.swap_first h68) (Seeds.swap_last h31) h101 h61)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL10 (r2006 m) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit52 (r4044 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h185 => Seeds.five3 (r2654 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0) (Seeds.swap_last h79))

theorem t611 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t610 ctx m h0 h7 h29 h31 h61 h68 h79 h101 h124 h128 h138 h156)
    (fun h69 => Seeds.unit60 (r641 m) h69 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t612 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => t611 ctx m h0 h7 h29 h31 h61 h79 h101 h124 h128 h138 h156)
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six8 (r120 m) h160 h79 h124 h128 (Seeds.swap_first h138) h61)
    (fun h161 => ctx.cL10 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h31)) h124 (Seeds.swap_first h7))

theorem t613 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t612 ctx m h0 h7 h29 h31 h45 h61 h79 h101 h124 h128 h138)
    (fun h62 => ctx.cL263 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_last h62) (Seeds.swap_last h128))
    (fun h63 => Seeds.five32 (r1946 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h128) h63 (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t614 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t609 ctx m h0 h7 h29 h31 h45 h100 h124 h128 h138)
    (fun h101 => t613 ctx m h0 h7 h29 h31 h45 h79 h101 h124 h128 h138)

theorem t615 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h79 : W79 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => ctx.cL24 (r2334 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h128) h45)
    (fun h122 => Seeds.unit60 (r4215 m) (Seeds.swap_last h79) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t614 ctx m h0 h7 h29 h31 h45 h79 h124 h128 h138)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t616 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h45 : W45 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t615 ctx m h0 h7 h29 h31 h45 h79 h128 h138)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => ctx.cL16 (r1922 m) h17 (Seeds.swap_last h81) (Seeds.swap_last h45) (Seeds.swap_last h31))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))

theorem t617 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h63 : W63 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL243 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_first h97) (Seeds.swap_first h156) (Seeds.swap_last h7) (Seeds.swap_first h17))
    (fun h157 => ctx.cL20 (r314 m) (Seeds.swap_last h31) h97 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six48 (r312 m) (Seeds.swap_first h63) (Seeds.swap_last h31) (Seeds.swap_last h0) h81 (Seeds.swap_last h68) h29 (Seeds.swap_first h17) (Seeds.swap_last h138) h160)
    (fun h161 => Seeds.unit72 (r2109 m) (Seeds.swap_first h128) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h138)))

theorem t618 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL20 (r168 m) (Seeds.swap_last h7) h61 h121)
    (fun h62 => ctx.cL263 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_last h62) (Seeds.swap_last h128))
    (fun h63 => t617 ctx m h0 h7 h17 h29 h31 h63 h68 h81 h97 h128 h138)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t619 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit107 (r2157 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h97)) h124 (Seeds.swap_last h17) (Seeds.swap_first h61))
    (fun h62 => ctx.cL263 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_last h62) (Seeds.swap_last h128))
    (fun h63 => Seeds.six48 (r312 m) (Seeds.swap_first h63) (Seeds.swap_last h31) (Seeds.swap_last h0) h81 (Seeds.swap_last h68) h29 (Seeds.swap_first h17) (Seeds.swap_last h138) h160)
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t620 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL243 (r3242 m) (Seeds.swap_first h29) (Seeds.swap_first h97) (Seeds.swap_first h156) (Seeds.swap_last h7) (Seeds.swap_first h17))
    (fun h157 => ctx.cL20 (r314 m) (Seeds.swap_last h31) h97 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t619 ctx m h0 h7 h17 h29 h31 h68 h81 h97 h124 h128 h138 h160)
    (fun h161 => ctx.cL10 (r3776 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h31)) h124 (Seeds.swap_first h7))

theorem t621 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h68 : W68 m) (h81 : W81 m) (h97 : W97 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t618 ctx m h0 h7 h17 h29 h31 h68 h81 h97 h121 h128 h138)
    (fun h122 => Seeds.unit60 (r4209 m) (Seeds.swap_last h97) h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t620 ctx m h0 h7 h17 h29 h31 h68 h81 h97 h124 h128 h138)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t622 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h81 : W81 m) (h97 : W97 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t621 ctx m h0 h7 h17 h29 h31 h68 h81 h97 h128 h138)
    (fun h69 => ctx.cL6 (r2966 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h81) (Seeds.swap_first h69) (Seeds.swap_last h0))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t623 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h97 : W97 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => t622 ctx m h0 h7 h17 h29 h31 h81 h97 h128 h138)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))

theorem t624 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h46 : W46 m) (h61 : W61 m) (h68 : W68 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.six26 (r3750 m) (Seeds.swap_last h138) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h180) (Seeds.swap_first h61) (Seeds.swap_first h7))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.six5 (r1560 m) h46 (Seeds.swap_first h138) h68 h182 (Seeds.swap_last h17) (Seeds.swap_first h7))
    (fun h183 => Seeds.unit72 (r4264 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h61) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h184 => Seeds.five0 (r566 m) (Seeds.swap_last h61) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t625 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch11 m
    (fun h66 => ctx.cL20 (r156 m) h66 h0 (Seeds.swap_first h128))
    (fun h67 => ctx.cL20 (r276 m) h67 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h68 => t624 ctx m h0 h7 h17 h46 h61 h68 h101 h124 h128 h138)
    (fun h69 => Seeds.unit60 (r1387 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h70 => ctx.cL20 (r3888 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_first h128) h0)
    (fun h71 => ctx.cL20 (r4008 m) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last h0))

theorem t626 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six8 (r120 m) h160 h79 h124 h128 (Seeds.swap_first h138) h61)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => t625 ctx m h0 h7 h17 h29 h46 h61 h81 h101 h124 h128 h138)
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => Seeds.five37 (r846 m) (Seeds.swap_first h0) h128 (Seeds.swap_last (Seeds.swap_first h29)) h31 (Seeds.swap_last h83))

theorem t627 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r239 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h7) (Seeds.swap_first h46) h61 h17)
    (fun h157 => Seeds.unit66 (r423 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h157) (Seeds.swap_first h46))
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t626 ctx m h0 h7 h17 h29 h31 h46 h61 h101 h124 h128 h138 h160)
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t628 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h101 : W101 m) (h124 : W124 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t627 ctx m h0 h7 h17 h29 h31 h46 h61 h101 h124 h128 h138)
    (fun h62 => ctx.cL263 (r252 m) h31 (Seeds.swap_last h0) h29 (Seeds.swap_last h62) (Seeds.swap_last h128))
    (fun h63 => Seeds.five32 (r1946 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_first h128) h63 (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h64 => Seeds.unit60 (r1351 m) (Seeds.swap_last h17) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t629 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h101 : W101 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit66 (r9 m) h101 h128 h121 (Seeds.swap_first h29))
    (fun h122 => Seeds.five37 (r972 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h7 (Seeds.swap_last (Seeds.swap_first h101)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t628 ctx m h0 h7 h17 h29 h31 h46 h101 h124 h128 h138)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t630 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => t623 ctx m h0 h7 h17 h29 h31 h97 h128 h138)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h101 => t629 ctx m h0 h7 h17 h29 h31 h46 h101 h128 h138)

theorem t631 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.unit6 (r2532 m) h29 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t616 ctx m h0 h7 h17 h29 h31 h45 h128 h138)
    (fun h46 => t630 ctx m h0 h7 h17 h29 h31 h46 h128 h138)
    (fun h47 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t632 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h96 : W96 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit100 (r100 m) h17 h121 h68 (Seeds.swap_last h96) (Seeds.swap_last h138))
    (fun h122 => ctx.cL28 (r1032 m) (Seeds.swap_last h33) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit100 (r4195 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_first h17) (Seeds.swap_first h29))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t633 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h43 : W43 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h128 : W128 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r617 m) h33 h138 (Seeds.swap_first h180))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.six52 (r1446 m) h43 (Seeds.swap_last h83) (Seeds.swap_last h182) h161 (Seeds.swap_first h7) h17 h64)
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => ctx.cL28 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h128) (Seeds.swap_first h68) (Seeds.swap_first h185) (Seeds.swap_last h33))

theorem t634 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit107 (r2155 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h157)) h64 h17 (Seeds.swap_first h121))
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => t633 ctx m h0 h7 h17 h33 h43 h64 h68 h83 h100 h128 h138 h161)

theorem t635 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t634 ctx m h0 h7 h17 h29 h33 h43 h64 h68 h83 h100 h121 h128 h138)
    (fun h122 => ctx.cL28 (r1032 m) (Seeds.swap_last h33) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t636 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h68 : W68 m) (h83 : W83 m) (h100 : W100 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cL24 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_last h0) (Seeds.swap_last h68) h43)
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.unit60 (r1357 m) (Seeds.swap_last h17) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h64 => t635 ctx m h0 h7 h17 h29 h33 h43 h64 h68 h83 h100 h128 h138)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t637 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h68 : W68 m) (h83 : W83 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => t632 ctx m h0 h7 h17 h29 h33 h68 h96 h128 h138)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => t636 ctx m h0 h7 h17 h29 h33 h43 h68 h83 h100 h128 h138)
    (fun h101 => Seeds.five34 (r3998 m) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h138) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h7))

theorem t638 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h43 : W43 m) (h68 : W68 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h81 => Seeds.five40 (r1214 m) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit0 (r1956 m) (Seeds.swap_last h17) (Seeds.swap_last h82))
    (fun h83 => t637 ctx m h0 h7 h17 h29 h33 h43 h68 h83 h128 h138)

theorem t639 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h79 : W79 m) (h96 : W96 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit100 (r100 m) h17 h121 h68 (Seeds.swap_last h96) (Seeds.swap_last h138))
    (fun h122 => ctx.cL28 (r1032 m) (Seeds.swap_last h33) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL243 (r1622 m) (Seeds.swap_first h138) h124 h128 (Seeds.swap_first h79) (Seeds.swap_first h96))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t640 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h101 : W101 m) (h128 : W128 m) (h138 : W138 m) (h157 : W157 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit66 (r9 m) h101 h128 h121 (Seeds.swap_first h29))
    (fun h122 => ctx.cL28 (r1032 m) (Seeds.swap_last h33) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit66 (r423 m) (Seeds.swap_first h17) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h157) (Seeds.swap_first h46))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t641 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h101 : W101 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => t640 ctx m h0 h7 h17 h29 h33 h46 h101 h128 h138 h157)
    (fun h158 => Seeds.unit0 (r1238 m) h128 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six64 (r926 m) h128 (Seeds.swap_last h17) (Seeds.swap_last h33) (Seeds.swap_first h160) (Seeds.swap_last h46) (Seeds.swap_last h138))
    (fun h161 => Seeds.unit0 (r3362 m) h101 h161)

theorem t642 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h79 : W79 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => t639 ctx m h0 h7 h17 h29 h33 h68 h79 h96 h128 h138)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h101 => t641 ctx m h0 h7 h17 h29 h33 h46 h101 h128 h138)

theorem t643 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h33 : W33 m) (h46 : W46 m) (h64 : W64 m) (h68 : W68 m) (h97 : W97 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r617 m) h33 h138 (Seeds.swap_first h180))
    (fun h181 => Seeds.five6 (r3870 m) (Seeds.swap_first h128) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h181) (Seeds.swap_last h97) (Seeds.swap_first h0))
    (fun h182 => Seeds.six5 (r1560 m) h46 (Seeds.swap_first h138) h68 h182 (Seeds.swap_last h17) (Seeds.swap_first h7))
    (fun h183 => Seeds.five35 (r2676 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h184 => Seeds.five0 (r1286 m) (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h185 => ctx.cL28 (r3864 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h128) (Seeds.swap_first h68) (Seeds.swap_first h185) (Seeds.swap_last h33))

theorem t644 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h97 : W97 m) (h121 : W121 m) (h128 : W128 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit66 (r729 m) h161 h68 h61 (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => Seeds.unit72 (r2109 m) (Seeds.swap_first h128) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h64 => t643 ctx m h0 h7 h17 h33 h46 h64 h68 h97 h121 h128 h138)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t645 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h68 : W68 m) (h97 : W97 m) (h128 : W128 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t644 ctx m h0 h7 h17 h29 h33 h46 h68 h97 h121 h128 h138 h161)
    (fun h122 => ctx.cL28 (r1032 m) (Seeds.swap_last h33) (Seeds.swap_last h128) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L88 ctx, L89 ctx, L145 ctx, L115 ctx, L128 ctx, L152 ctx, t631 ctx, t632 ctx, t638 ctx, t642 ctx, t645 ctx⟩

end SevenDirections.Checked.B7
