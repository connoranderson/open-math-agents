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
import FourLabels30
import FourLabels31
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 25. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B24

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL44 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W123 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL210 : ∀ m : Model G, W0 m → W7 m → W121 m → W128 m → W142 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL151 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W80 m → W123 m → False
  cL261 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W156 m → False
  cL191 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W123 m → W185 m → False
  ct2012 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W61 m → W69 m → W124 m → W126 m → W160 m → False
  ct2014 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W61 m → W69 m → W125 m → W126 m → W160 m → W182 m → False

theorem t1938 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.six80 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h0) (Seeds.swap_last h139) (Seeds.swap_last h124) (Seeds.swap_last h32) h7 h100)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1939 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.five35 (r1832 m) (Seeds.swap_first h138) (Seeds.swap_last h63) (Seeds.swap_last h16) (Seeds.swap_first h67) (Seeds.swap_first h32))
    (fun h139 => t1938 ctx m h0 h7 h16 h28 h32 h63 h67 h124 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit100 (r465 m) h63 (Seeds.swap_last h143) h67 (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h124)))

theorem t1940 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL242 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h82 => ctx.cL16 (r3686 m) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_first h63) (Seeds.swap_first h28))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1941 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => Seeds.unit74 (r4299 m) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h43)) h0)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL210 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h161) (Seeds.swap_last h100))

theorem t1942 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t1940 ctx m h7 h16 h28 h43 h63 h67 h98 h124 h138)
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => t1941 ctx m h0 h28 h33 h43 h63 h67 h100 h124)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1943 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h158 : W158 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.six8 (r1884 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) h47 (Seeds.swap_last h63))
    (fun h98 => Seeds.five35 (r3038 m) (Seeds.swap_first h124) (Seeds.swap_last h47) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h67))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.six25 (r2670 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h47)) h100 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1944 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.five36 (r3084 m) (Seeds.swap_last h47) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h81 => ctx.cL242 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h82 => Seeds.unit60 (r1371 m) h160 (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1945 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1944 ctx m h7 h16 h28 h47 h63 h67 h97 h124 h129 h138 h160)
    (fun h98 => Seeds.five35 (r3038 m) (Seeds.swap_first h124) (Seeds.swap_last h47) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h67))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1946 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => t1943 ctx m h0 h7 h16 h28 h33 h47 h63 h67 h124 h158)
    (fun h159 => ctx.cL165 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h0 h159 h47)
    (fun h160 => t1945 ctx m h0 h7 h16 h28 h47 h63 h67 h124 h129 h138 h160)
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t1947 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1946 ctx m h0 h7 h16 h28 h33 h47 h63 h67 h124 h129 h138)
    (fun h130 => Seeds.unit60 (r685 m) h47 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL286 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h28) (Seeds.swap_last h33))

theorem t1948 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => t1942 ctx m h0 h7 h16 h28 h33 h43 h63 h67 h124 h138)
    (fun h44 => ctx.cL20 (r1620 m) (Seeds.swap_first h138) (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t1947 ctx m h0 h7 h16 h28 h33 h47 h63 h67 h124 h138)

theorem t1949 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h63 : W63 m) (h97 : W97 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.five37 (r3374 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => ctx.cL152 (r1728 m) (Seeds.swap_last h63) (Seeds.swap_last h124) h0 (Seeds.swap_last h82) (Seeds.swap_first h97))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1950 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit100 (r2390 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h67) h139)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL152 (r554 m) (Seeds.swap_last h44) (Seeds.swap_last h97) h33 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t1949 ctx m h0 h7 h16 h28 h33 h47 h63 h97 h124 h139)

theorem t1951 (_ctx : Inputs G) (m : Model G) (h33 : W33 m) (h63 : W63 m) (h100 : W100 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit72 (r1377 m) h124 (Seeds.swap_last h100) h182 (Seeds.swap_last h33) h139)
    (fun h183 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit66 (r391 m) (Seeds.swap_first h33) (Seeds.swap_first h139) h185 h100)

theorem t1952 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1950 ctx m h0 h7 h16 h28 h33 h63 h67 h97 h124 h139)
    (fun h98 => ctx.cL243 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => t1951 ctx m h33 h63 h100 h124 h139)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1953 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h63 : W63 m) (h67 : W67 m) (h79 : W79 m) (h142 : W142 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit60 (r1347 m) h142 h63 (Seeds.swap_first h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1954 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h63 : W63 m) (h67 : W67 m) (h142 : W142 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1953 ctx m h0 h7 h16 h28 h63 h67 h79 h142)
    (fun h80 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h81 => ctx.cL22 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h63) (Seeds.swap_last h142) h67 h0)
    (fun h82 => Seeds.unit0 (r1922 m) h82 h142)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1955 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t1948 ctx m h0 h7 h16 h28 h33 h63 h67 h124 h138)
    (fun h139 => t1952 ctx m h0 h7 h16 h28 h33 h63 h67 h124 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => t1954 ctx m h0 h7 h16 h28 h63 h67 h142)
    (fun h143 => Seeds.five36 (r2198 m) (Seeds.swap_first h63) (Seeds.swap_first h33) (Seeds.swap_last h124) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t1956 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h97 : W97 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1957 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL242 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h139 => Seeds.unit59 (r1902 m) (Seeds.swap_last h35) h81 (Seeds.swap_last h16) (Seeds.swap_last h63) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.six62 (r1872 m) (Seeds.swap_first h28) (Seeds.swap_first h35) (Seeds.swap_last h142) h0 (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h143 => t1956 ctx m h0 h7 h16 h28 h35 h97 h124 h143)

theorem t1958 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => t1957 ctx m h0 h7 h16 h28 h35 h63 h67 h81 h97 h124)
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1959 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => ctx.cL243 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t1960 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL242 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h139 => ctx.cL243 (r320 m) (Seeds.swap_last h67) h98 (Seeds.swap_first h63) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.six85 (r3086 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h81)) h143 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h43) (Seeds.swap_first h124))

theorem t1961 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t1960 ctx m h7 h16 h35 h43 h63 h67 h81 h98 h124)
    (fun h82 => Seeds.unit60 (r1381 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1962 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => t1959 ctx m h7 h16 h42 h63 h67 h98 h124)
    (fun h43 => t1961 ctx m h7 h16 h28 h35 h43 h63 h67 h98 h124)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h28 (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1963 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1958 ctx m h0 h7 h16 h28 h35 h63 h67 h97 h124)
    (fun h98 => t1962 ctx m h0 h7 h16 h28 h35 h63 h67 h98 h124)
    (fun h99 => Seeds.unit61 (r1421 m) h7 h28 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1964 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h63 : W63 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t1939 ctx m h0 h7 h16 h28 h32 h63 h67 h124)
    (fun h33 => t1955 ctx m h0 h7 h16 h28 h33 h63 h67 h124)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1963 ctx m h0 h7 h16 h28 h35 h63 h67 h124)

theorem t1965 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r1555 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h138)) h124 h32)
    (fun h139 => Seeds.five40 (r518 m) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h32) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t1966 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => t1965 ctx m h7 h16 h32 h42 h65 h67 h97 h124)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))

theorem t1967 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit83 (r3546 m) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h143) (Seeds.swap_first h124) (Seeds.swap_last h182) h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => ctx.cL6 (r488 m) h32 (Seeds.swap_last h43) (Seeds.swap_last h159) (Seeds.swap_first h182))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL36 (r26 m) (Seeds.swap_last h0) h32 h124 (Seeds.swap_first h161))

theorem t1968 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h43 => t1967 ctx m h0 h16 h28 h32 h43 h67 h100 h124 h143 h182)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))

theorem t1969 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit107 (r703 m) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h180) h7 h32 (Seeds.swap_first h65))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t1968 ctx m h0 h7 h16 h28 h32 h65 h67 h100 h124 h143 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2648 m) h100 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1970 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r1071 m) (Seeds.swap_first h124) (Seeds.swap_last h100) h138 (Seeds.swap_last h16) (Seeds.swap_last h65))
    (fun h139 => Seeds.five40 (r518 m) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h32) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t1969 ctx m h0 h7 h16 h28 h32 h65 h67 h100 h124 h143)

theorem t1971 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1966 ctx m h7 h16 h28 h32 h65 h67 h97 h124)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t1970 ctx m h0 h7 h16 h28 h32 h65 h67 h100 h124)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1972 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h81 : W81 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.five40 (r1928 m) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h142) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1973 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => t1972 ctx m h0 h7 h16 h28 h33 h44 h65 h81 h97 h124)
    (fun h82 => Seeds.unit6 (r1922 m) h82 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1974 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.five32 (r2570 m) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h33) h47 (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL117 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h7 (Seeds.swap_last (Seeds.swap_first h47)) h184)
    (fun h185 => ctx.cL165 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h185) (Seeds.swap_last h67) (Seeds.swap_last h124) (Seeds.swap_first h28))

theorem t1975 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => ctx.cL242 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h82 => t1974 ctx m h0 h7 h16 h28 h33 h47 h65 h67 h82 h124)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1976 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t1975 ctx m h0 h7 h16 h28 h33 h47 h65 h67 h97 h124 h138)
    (fun h139 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t1977 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r2792 m) (Seeds.swap_last h124) (Seeds.swap_first h42) (Seeds.swap_first h7) (Seeds.swap_first h33) (Seeds.swap_last h65))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => t1973 ctx m h0 h7 h16 h28 h33 h44 h65 h67 h97 h124)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t1976 ctx m h0 h7 h16 h28 h33 h47 h65 h67 h97 h124)

theorem t1978 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit100 (r4199 m) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h131 => Seeds.five21 (r536 m) h98 h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t1979 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit80 (r3619 m) (Seeds.swap_last h139) (Seeds.swap_last h129) h7 (Seeds.swap_first h185) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h130 => Seeds.six81 (r1202 m) (Seeds.swap_first h65) (Seeds.swap_last h139) h28 (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h130) h16 (Seeds.swap_first h0) (Seeds.swap_first h185) (Seeds.swap_last h67) (Seeds.swap_last h81))
    (fun h131 => Seeds.five21 (r536 m) h98 h65 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h139)))

theorem t1980 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => t1978 ctx m h0 h7 h16 h28 h65 h67 h81 h98 h124 h139 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL138 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h139) (Seeds.swap_first h43))
    (fun h185 => t1979 ctx m h0 h7 h16 h28 h33 h65 h67 h81 h98 h124 h139 h185)

theorem t1981 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit72 (r2792 m) (Seeds.swap_last h124) (Seeds.swap_first h42) (Seeds.swap_first h7) (Seeds.swap_first h33) (Seeds.swap_last h65))
    (fun h43 => t1980 ctx m h0 h7 h16 h28 h33 h43 h65 h67 h81 h98 h124 h139)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))

theorem t1982 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => ctx.cL242 (r1622 m) (Seeds.swap_first h138) h124 (Seeds.swap_first h7) (Seeds.swap_last h16) (Seeds.swap_last h81) (Seeds.swap_first h67))
    (fun h139 => t1981 ctx m h0 h7 h16 h28 h33 h65 h67 h81 h98 h124 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL243 (r1812 m) h81 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) h67 h33)

theorem t1983 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t1982 ctx m h0 h7 h16 h28 h33 h65 h67 h81 h98 h124)
    (fun h82 => Seeds.six6 (r1832 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h67))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1984 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h65 : W65 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r1071 m) (Seeds.swap_first h124) (Seeds.swap_last h100) h138 (Seeds.swap_last h16) (Seeds.swap_last h65))
    (fun h139 => Seeds.unit100 (r2992 m) (Seeds.swap_last h100) (Seeds.swap_last h0) (Seeds.swap_last h161) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h67))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit66 (r123 m) h100 h142 h124 h65)
    (fun h143 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t1985 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h100 : W100 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h159 => ctx.cL300 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h100) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h67)))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => t1984 ctx m h0 h16 h65 h67 h100 h124 h161)

theorem t1986 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1977 ctx m h0 h7 h16 h28 h33 h65 h67 h97 h124)
    (fun h98 => t1983 ctx m h0 h7 h16 h28 h33 h65 h67 h98 h124)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t1985 ctx m h0 h16 h28 h33 h65 h67 h100 h124)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1987 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => Seeds.six14 (r3326 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h97) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit52 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h7))
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t1988 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h44 : W44 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => ctx.cL152 (r126 m) h7 h0 (Seeds.swap_first h65) h44 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL22 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h142) (Seeds.swap_last h67) (Seeds.swap_last h97))
    (fun h143 => ctx.cL20 (r4110 m) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1989 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => t1987 ctx m h0 h7 h16 h28 h35 h42 h65 h97 h124)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => t1988 ctx m h0 h7 h16 h35 h44 h65 h67 h97 h124)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1990 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h124 : W124 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => ctx.cL89 (r1856 m) (Seeds.swap_last h124) h180 (Seeds.swap_last h143) (Seeds.swap_first h0) (Seeds.swap_first h156))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL278 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h43) (Seeds.swap_last h0))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1991 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t1990 ctx m h0 h7 h28 h43 h65 h98 h124 h143 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.five18 (r1494 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h124) (Seeds.swap_first h28) (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit60 (r2044 m) h67 h43 h159)
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t1992 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h43 => t1991 ctx m h0 h7 h28 h35 h43 h65 h67 h98 h124 h143)
    (fun h44 => Seeds.unit0 (r488 m) h44 h98)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1993 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r3465 m) h138 (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h139 => Seeds.unit107 (r1392 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h0) h139 (Seeds.swap_last h35))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => t1992 ctx m h0 h7 h16 h28 h35 h65 h67 h98 h124 h143)

theorem t1994 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1989 ctx m h0 h7 h16 h28 h35 h65 h67 h97 h124)
    (fun h98 => t1993 ctx m h0 h7 h16 h28 h35 h65 h67 h98 h124)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1995 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => t1971 ctx m h0 h7 h16 h28 h32 h65 h67 h124)
    (fun h33 => t1986 ctx m h0 h7 h16 h28 h33 h65 h67 h124)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1994 ctx m h0 h7 h16 h28 h35 h65 h67 h124)

theorem t1996 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t1964 ctx m h0 h7 h16 h28 h63 h67 h124)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1995 ctx m h0 h7 h16 h28 h65 h67 h124)

theorem L197 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h67 : W67 m) (h124 : W124 m) : False :=
  t1996 ctx m h0 h7 h16 h28 h67 h124

theorem t1997 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1998 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1997 ctx m h0 h7 h16 h28 h65 h80 h123)

theorem L151 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h80 : W80 m) (h123 : W123 m) : False :=
  t1998 ctx m h0 h7 h16 h28 h80 h123

theorem t1999 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h123 : W123 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => ctx.cL140 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h156) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16))

theorem L261 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h123 : W123 m) (h156 : W156 m) : False :=
  t1999 ctx m h0 h7 h16 h28 h123 h156

theorem t2000 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h66 : W66 m) (h98 : W98 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.six45 (r2526 m) h66 (Seeds.swap_last h185) (Seeds.swap_last h7) (Seeds.swap_last h130) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h79) (Seeds.swap_last h0))
    (fun h80 => L151 ctx m h0 h7 h16 h28 h80 h123)
    (fun h81 => ctx.cL152 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h82 => Seeds.six14 (r288 m) (Seeds.swap_last h130) (Seeds.swap_last h7) h16 h98 h82 h66 (Seeds.swap_last h0))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2001 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h66 : W66 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => ctx.cL6 (r3444 m) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h98 => t2000 ctx m h0 h7 h16 h28 h33 h66 h98 h123 h130 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2002 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => t2001 ctx m h0 h7 h16 h28 h33 h65 h66 h123 h130 h185)
    (fun h67 => ctx.cL254 m h0 h7 h16 h28 h67 h123)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL6 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69) (Seeds.swap_first h185))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2003 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL152 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h7) (Seeds.swap_last h28))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t2002 ctx m h0 h7 h16 h28 h33 h65 h123 h130 h185)
    (fun h131 => L151 ctx (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h131) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t2004 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h123 : W123 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => L151 ctx m h0 h7 h16 h28 h80 h123)
    (fun h81 => ctx.cL152 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h82 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2005 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h97 : W97 m) (h123 : W123 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => L151 ctx m h0 h7 h16 h28 h80 h123)
    (fun h81 => ctx.cL152 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h82 => Seeds.six13 (r1806 m) h185 (Seeds.swap_last h82) h141 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h16) h42 h35 (Seeds.swap_last h123))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2006 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h123 : W123 m) (h141 : W141 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => t2005 ctx m h0 h7 h16 h28 h35 h42 h97 h123 h141 h185)
    (fun h98 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2007 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit66 (r183 m) (Seeds.swap_first h35) (Seeds.swap_last h123) (Seeds.swap_first h138) (Seeds.swap_first h16))
    (fun h139 => t2004 ctx m h0 h7 h16 h28 h35 h65 h123 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t2006 ctx m h0 h7 h16 h28 h35 h42 h65 h123 h141 h185)
    (fun h142 => Seeds.unit60 (r661 m) h35 (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2008 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => t2007 ctx m h0 h7 h16 h28 h35 h42 h65 h123 h185)
    (fun h43 => ctx.cL42 m h0 h7 h16 h28 h43 h123)
    (fun h44 => ctx.cL44 m h0 h7 h28 h44 h123)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit60 (r2094 m) (Seeds.swap_last h65) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t2009 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.five37 (r1598 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_first h32))
    (fun h33 => t2003 ctx m h0 h7 h16 h28 h33 h65 h123 h185)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t2008 ctx m h0 h7 h16 h28 h35 h65 h123 h185)

theorem t2010 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2009 ctx m h0 h7 h16 h28 h65 h123 h185)

theorem L191 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h123 : W123 m) (h185 : W185 m) : False :=
  t2010 ctx m h0 h7 h16 h28 h123 h185

theorem t2011 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h124 : W124 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit60 (r1377 m) h160 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => Seeds.six49 (r2478 m) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h81) (Seeds.swap_first h61) h160 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h124))
    (fun h82 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2012 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h124 : W124 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2011 ctx m h0 h7 h16 h28 h31 h42 h61 h69 h124 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.five3 (r3372 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h143 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))

theorem t2013 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit60 (r1377 m) h160 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h81 => Seeds.six56 (r1980 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h160)) h182 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h125) (Seeds.swap_first h61) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h82 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2014 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2013 ctx m h0 h7 h16 h28 h31 h42 h61 h69 h125 h126 h139 h160 h182)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => L197 ctx (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h142 => Seeds.five3 (r3372 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h143 => Seeds.unit6 (r2726 m) (Seeds.swap_last h160) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h143)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L197 ctx, L151 ctx, L261 ctx, L191 ctx, t2012 ctx, t2014 ctx⟩

end SevenDirections.Checked.B24
