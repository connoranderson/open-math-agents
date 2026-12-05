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
import FourLabels41

/-! Conditional deductions for the seven-point chord proof, block 17. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B16

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL89 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W123 m → False
  cL145 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W123 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL281 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W158 m → False
  ct1298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W67 m → W81 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL87 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W67 m → W81 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  ct1336 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W42 m → W79 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL17 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W123 m → False
  cL90 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W47 m → W123 m → False
  ct1372 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W69 m → W79 m → W123 m → False
  ct1379 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W65 m → W69 m → W82 m → W123 m → False

theorem t1299 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h138 : W138 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h43 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL74 (r2912 m) (Seeds.swap_first h62) (Seeds.swap_first h81) (Seeds.swap_first h45) h67 (Seeds.swap_last h14))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) (h158 : W158 m) : False :=
  branch23 m
    (fun h138 => t1299 ctx m h0 h7 h14 h27 h35 h62 h67 h81 h138)
    (fun h139 => Seeds.unit60 (r4239 m) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h140 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1301 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h62 : W62 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit60 (r4233 m) (Seeds.swap_last h157) (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h158 => t1300 ctx m h0 h7 h14 h27 h35 h62 h67 h81 h158)
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.unit66 (r735 m) (Seeds.swap_first h161) h62 h67 (Seeds.swap_last (Seeds.swap_first h35)))

theorem t1302 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r974 m) h27 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => ctx.cL281 m h0 h7 h14 h27 h65 h158)
    (fun h159 => Seeds.five35 (r3420 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h160 => Seeds.unit66 (r1731 m) (Seeds.swap_last h14) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h27)) h0)
    (fun h161 => Seeds.five2 (r2688 m) (Seeds.swap_last (Seeds.swap_first h129)) h35 (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h124))

theorem t1303 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) (h129 : W129 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => t1302 ctx m h0 h7 h14 h27 h35 h45 h65 h81 h124 h129)
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1304 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h129 : W129 m) : False :=
  branch20 m
    (fun h120 => Seeds.six39 (r3132 m) (Seeds.swap_last h129) (Seeds.swap_last h27) h67 (Seeds.swap_first h35) (Seeds.swap_last h14) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t1303 ctx m h0 h7 h14 h27 h35 h65 h81 h124 h129)
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem t1305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.six37 (r126 m) h27 (Seeds.swap_last h14) h43 h81 h0 h7 h35)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => ctx.cL145 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h184) (Seeds.swap_first h45))
    (fun h46 => Seeds.unit6 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h46)))
    (fun h47 => ctx.cL20 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h35) (Seeds.swap_last h47))

theorem t1306 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h124 : W124 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.five34 (r2550 m) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h130) h14)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit74 (r4273 m) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h67)) h7)
    (fun h184 => t1305 ctx m h0 h7 h14 h27 h35 h65 h81 h124 h184)
    (fun h185 => Seeds.unit6 (r3416 m) h185 (Seeds.swap_first h124) (Seeds.swap_first h130))

theorem t1307 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit61 (r684 m) h35 (Seeds.swap_last h0) h67 (Seeds.swap_last h130) (Seeds.swap_last h120))
    (fun h121 => Seeds.unit0 (r960 m) h27 h121)
    (fun h122 => ctx.cK55 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h122) h7 h65)
    (fun h123 => Seeds.unit52 (r126 m) h7 h0 h27 h123)
    (fun h124 => t1306 ctx m h0 h7 h14 h27 h35 h65 h67 h81 h124 h130)
    (fun h125 => Seeds.five13 (r3204 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h27)) h0)

theorem t1308 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r128 m) h7 (Seeds.swap_last h14) h67 h27 (Seeds.swap_last (Seeds.swap_first h126)))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t1304 ctx m h0 h7 h14 h27 h35 h65 h67 h81 h129)
    (fun h130 => t1307 ctx m h0 h7 h14 h27 h35 h65 h67 h81 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1309 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h35 : W35 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => t1301 ctx m h0 h7 h14 h27 h35 h62 h67 h81)
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h65 => t1308 ctx m h0 h7 h14 h27 h35 h65 h67 h81)

theorem t1310 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h67 : W67 m) (h81 : W81 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => ctx.ct1298 m h0 h7 h14 h27 h34 h67 h81)
    (fun h35 => t1309 ctx m h0 h7 h14 h27 h35 h67 h81)

theorem L87 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h67 : W67 m) (h81 : W81 m) : False :=
  t1310 ctx m h0 h7 h14 h27 h67 h81

theorem t1311 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h61 : W61 m) (h98 : W98 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => ctx.cL276 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h157 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five21 (r2408 m) (Seeds.swap_first h69) h98 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.six25 (r84 m) h34 (Seeds.swap_last h127) h0 (Seeds.swap_first h71) h14 (Seeds.swap_last h140))

theorem t1312 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h61 : W61 m) (h98 : W98 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t1311 ctx m h0 h7 h14 h27 h34 h61 h98 h127 h140 h157)
    (fun h35 => ctx.cL165 (r3962 m) (Seeds.swap_first h35) (Seeds.swap_first h98) (Seeds.swap_last h157) (Seeds.swap_last (Seeds.swap_first h61)) h7)

theorem t1313 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h61 : W61 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t1312 ctx m h0 h7 h14 h27 h61 h98 h120 h127 h140 h157)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h130 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1314 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h61 : W61 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r1010 m) (Seeds.swap_last h27) h157 h120 h14 (Seeds.swap_first h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => t1313 ctx m h0 h7 h14 h27 h61 h98 h120 h140 h157)
    (fun h99 => Seeds.unit66 (r1873 m) h0 (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_last (Seeds.swap_first h99)) h61)
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => ctx.cL47 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_last h120) (Seeds.swap_first h14) (Seeds.swap_last h101))

theorem t1315 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h34 : W34 m) (h98 : W98 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => ctx.cL276 (r1038 m) (Seeds.swap_last h127) (Seeds.swap_last h34) h157 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h14) (Seeds.swap_first h66))
    (fun h67 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.five21 (r2408 m) (Seeds.swap_first h69) h98 (Seeds.swap_first h27) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h140))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.six25 (r84 m) h34 (Seeds.swap_last h127) h0 (Seeds.swap_first h71) h14 (Seeds.swap_last h140))

theorem t1316 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h98 : W98 m) (h120 : W120 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r3325 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => Seeds.unit0 (r1020 m) (Seeds.swap_last h27) (Seeds.swap_last h33))
    (fun h34 => t1315 ctx m h0 h7 h14 h27 h34 h98 h127 h140 h157)
    (fun h35 => Seeds.unit100 (r3944 m) (Seeds.swap_last h127) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h98) (Seeds.swap_first h120))

theorem t1317 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h98 : W98 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => t1316 ctx m h0 h7 h14 h27 h98 h120 h127 h140 h157)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.five21 (r1712 m) h129 h140 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_first h98))
    (fun h130 => ctx.cL143 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_last h98) (Seeds.swap_first h157) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1318 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch16 m
    (fun h96 => ctx.cL47 (r1010 m) (Seeds.swap_last h27) h157 h120 h14 (Seeds.swap_first h96))
    (fun h97 => Seeds.unit60 (r2060 m) h0 (Seeds.swap_last h97) (Seeds.swap_last h157))
    (fun h98 => t1317 ctx m h0 h7 h14 h27 h65 h98 h120 h140 h157)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2067 m) h140 h27 (Seeds.swap_first h100))
    (fun h101 => ctx.cL47 (r1140 m) h157 (Seeds.swap_last h27) (Seeds.swap_last h120) (Seeds.swap_first h14) (Seeds.swap_last h101))

theorem t1319 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h120 : W120 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1314 ctx m h0 h7 h14 h27 h61 h120 h140 h157)
    (fun h62 => ctx.cL11 (r870 m) h120 (Seeds.swap_first h0) h14 (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.five34 (r3272 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h14))
    (fun h65 => t1318 ctx m h0 h7 h14 h27 h65 h120 h140 h157)

theorem t1320 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h82 : W82 m) (h120 : W120 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six25 (r1574 m) (Seeds.swap_first h0) h27 (Seeds.swap_last (Seeds.swap_first h120)) h61 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h62 => ctx.cL11 (r870 m) h120 (Seeds.swap_first h0) h14 (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => ctx.cL276 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h120)) h0 (Seeds.swap_last (Seeds.swap_first h27)))
    (fun h65 => ctx.cL243 (r1992 m) (Seeds.swap_last h82) (Seeds.swap_last h141) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h27))

theorem t1321 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h82 : W82 m) (h120 : W120 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t1320 ctx m h0 h7 h14 h27 h42 h82 h120 h141)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL66 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) h27 (Seeds.swap_first h0))
    (fun h47 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)

theorem t1322 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h42 : W42 m) (h83 : W83 m) (h120 : W120 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.six25 (r1574 m) (Seeds.swap_first h0) h27 (Seeds.swap_last (Seeds.swap_first h120)) h61 (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h62 => ctx.cL11 (r870 m) h120 (Seeds.swap_first h0) h14 (Seeds.swap_first h62))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit72 (r1363 m) (Seeds.swap_first h14) h64 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h65 => Seeds.five7 (r2214 m) h65 (Seeds.swap_first h27) h83 h42 (Seeds.swap_last h14))

theorem t1323 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h83 : W83 m) (h120 : W120 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch7 m
    (fun h42 => t1322 ctx m h0 h7 h14 h27 h42 h83 h120)
    (fun h43 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h46 => ctx.cL66 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h141)) h27 (Seeds.swap_first h0))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1324 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h120 : W120 m) (h141 : W141 m) (h157 : W157 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => t1321 ctx m h0 h7 h14 h27 h82 h120 h141 h157)
    (fun h83 => t1323 ctx m h0 h7 h14 h27 h83 h120 h141 h157)

theorem t1325 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h120 : W120 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h140 => t1319 ctx m h0 h7 h14 h27 h120 h140 h157)
    (fun h141 => t1324 ctx m h0 h7 h14 h27 h120 h141 h157)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem L300 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h120 : W120 m) (h157 : W157 m) : False :=
  t1325 ctx m h0 h7 h14 h27 h120 h157

theorem t1326 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h33 : W33 m) (h69 : W69 m) (h83 : W83 m) (h98 : W98 m) (h120 : W120 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit60 (r3508 m) h138 h33 h69)
    (fun h139 => Seeds.unit60 (r604 m) h33 h139 h183)
    (fun h140 => Seeds.six1 (r246 m) (Seeds.swap_last h140) (Seeds.swap_last h130) (Seeds.swap_last h0) h98 h7 h14)
    (fun h141 => Seeds.unit100 (r3826 m) (Seeds.swap_last h141) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h120))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1327 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h83 : W83 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.five13 (r3878 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h61))
    (fun h98 => t1326 ctx m h0 h7 h14 h33 h69 h83 h98 h120 h130 h183)
    (fun h99 => Seeds.unit6 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => ctx.cL20 (r974 m) h33 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1328 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h160 : W160 m) (h183 : W183 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL165 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) (Seeds.swap_first h61) (Seeds.swap_last h79))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.five3 (r4038 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h82 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h83 => t1327 ctx m h0 h7 h14 h28 h33 h61 h69 h83 h120 h130 h160 h183)

theorem t1329 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit0 (r2552 m) h159 h183)
    (fun h160 => t1328 ctx m h0 h7 h14 h28 h33 h61 h69 h120 h130 h160 h183)
    (fun h161 => ctx.cL145 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 (Seeds.swap_first h161) (Seeds.swap_first h69))

theorem t1330 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) (h183 : W183 m) : False :=
  branch20 m
    (fun h120 => t1329 ctx m h0 h7 h14 h28 h33 h61 h69 h120 h130 h183)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h124 => ctx.cL89 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h14 h124 (Seeds.swap_first h69))
    (fun h125 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))

theorem t1331 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit59 (r837 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h130) h28 h14)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => t1330 ctx m h0 h7 h14 h28 h33 h61 h69 h130 h183)
    (fun h184 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => ctx.cL152 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_first h33) (Seeds.swap_last h14))

theorem t1332 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1331 ctx m h0 h7 h14 h28 h33 h61 h69 h130)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit92 (r1383 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h65) (Seeds.swap_first h14) h130 (Seeds.swap_last h28))

theorem t1333 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h69 : W69 m) : False :=
  branch21 m
    (fun h126 => ctx.cK63 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h126 h14 (Seeds.swap_first h69))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => t1332 ctx m h0 h7 h14 h28 h33 h69 h130)
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem L45 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h33 : W33 m) (h69 : W69 m) : False :=
  t1333 ctx m h0 h7 h14 h28 h33 h69

theorem t1334 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.five35 (r482 m) (Seeds.swap_last h42) (Seeds.swap_last h66) h28 h63 (Seeds.swap_first h125))
    (fun h67 => Seeds.unit60 (r2057 m) h67 h42 (Seeds.swap_first h156))
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit100 (r3457 m) h42 (Seeds.swap_first h71) (Seeds.swap_first h28) (Seeds.swap_first h125) (Seeds.swap_first h14))

theorem t1335 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit60 (r2063 m) h61 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t1334 ctx m h0 h14 h28 h34 h42 h63 h125 h156)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1336 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h79 : W79 m) : False :=
  branch23 m
    (fun h138 => ctx.cL24 m h0 h7 h28 h34 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six5 (r566 m) (Seeds.swap_last (Seeds.swap_first h140)) (Seeds.swap_last h14) (Seeds.swap_first h28) (Seeds.swap_last h0) (Seeds.swap_last h42) (Seeds.swap_last h79))
    (fun h141 => ctx.cL163 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h141) h28 h7)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1337 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h61 : W61 m) (h81 : W81 m) (h101 : W101 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit111 (r2794 m) h160 (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_first h61) h126 (Seeds.swap_last h81))
    (fun h127 => ctx.cL66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h34) h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit66 (r247 m) (Seeds.swap_first h81) (Seeds.swap_first h129) h160 h101)
    (fun h130 => Seeds.unit66 (r2223 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last h7) h42 (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1338 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h61 : W61 m) (h101 : W101 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1336 ctx m h0 h7 h14 h28 h34 h42 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1337 ctx m h0 h7 h14 h28 h34 h42 h61 h81 h101 h125 h160)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t1339 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h63 : W63 m) (h67 : W67 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r1389 m) h125 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => Seeds.unit80 (r574 m) (Seeds.swap_first h28) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h0) (Seeds.swap_first h81) h14)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t1340 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h63 : W63 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.five35 (r482 m) (Seeds.swap_last h42) (Seeds.swap_last h66) h28 h63 (Seeds.swap_first h125))
    (fun h67 => t1339 ctx m h0 h7 h14 h28 h34 h63 h67 h125 h160)
    (fun h68 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => ctx.cL20 (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h34 h70)
    (fun h71 => Seeds.unit100 (r3457 m) h42 (Seeds.swap_first h71) (Seeds.swap_first h28) (Seeds.swap_first h125) (Seeds.swap_first h14))

theorem t1341 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h101 : W101 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1338 ctx m h0 h7 h14 h28 h34 h42 h61 h101 h125 h160)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t1340 ctx m h0 h7 h14 h28 h34 h42 h63 h125 h160)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1342 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL20 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h97 => ctx.cL20 (r2940 m) (Seeds.swap_first h97) (Seeds.swap_first h28) (Seeds.swap_first h34))
    (fun h98 => ctx.cL12 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h98) h28)
    (fun h99 => ctx.cL20 (r3252 m) (Seeds.swap_first h99) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t1341 ctx m h0 h7 h14 h28 h34 h42 h101 h125 h160)

theorem t1343 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h42 : W42 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => t1335 ctx m h0 h7 h14 h28 h34 h42 h125 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t1342 ctx m h0 h7 h14 h28 h34 h42 h125 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t1344 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h61 : W61 m) (h125 : W125 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit72 (r652 m) h34 (Seeds.swap_last (Seeds.swap_first h180)) h126 h61 h14)
    (fun h127 => ctx.cL66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h34) h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h130 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1345 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => t1344 ctx m h0 h7 h14 h28 h34 h61 h125 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit60 (r1333 m) h14 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t1346 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h63 : W63 m) (h81 : W81 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => ctx.cL165 (r1250 m) (Seeds.swap_last h34) (Seeds.swap_last h156) h43 (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h63))
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t1347 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h125 : W125 m) (h156 : W156 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1345 ctx m h0 h7 h14 h28 h34 h43 h61 h81 h125)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t1346 ctx m h7 h28 h34 h43 h63 h81 h125 h156)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1348 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h61 : W61 m) (h81 : W81 m) (h125 : W125 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit72 (r652 m) h34 (Seeds.swap_last (Seeds.swap_first h180)) h126 h61 h14)
    (fun h127 => ctx.cL66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h7) (Seeds.swap_last h34) h127)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.five37 (r792 m) h34 h28 h129 (Seeds.swap_first h160) h81)
    (fun h130 => Seeds.unit66 (r1021 m) (Seeds.swap_first h14) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h180) (Seeds.swap_first h130))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1349 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h81 : W81 m) (h125 : W125 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1348 ctx m h0 h7 h14 h28 h34 h61 h81 h125 h160 h180)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit80 (r574 m) (Seeds.swap_first h28) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last h0) (Seeds.swap_first h81) h14)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1350 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h125 : W125 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t1349 ctx m h0 h7 h14 h28 h34 h81 h125 h160 h180)
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit60 (r2115 m) h185 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t1351 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h81 : W81 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => t1347 ctx m h0 h7 h14 h28 h34 h43 h81 h125 h156)
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1214 m) h34 (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => t1350 ctx m h0 h7 h14 h28 h34 h43 h81 h125 h160)
    (fun h161 => Seeds.unit6 (r3386 m) h161 (Seeds.swap_first h28) (Seeds.swap_first h34))

theorem t1352 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h43 : W43 m) (h125 : W125 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1351 ctx m h0 h7 h14 h28 h34 h43 h81 h125)
    (fun h82 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h83 => Seeds.unit60 (r2125 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem t1353 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h125 : W125 m) : False :=
  branch7 m
    (fun h42 => t1343 ctx m h0 h7 h14 h28 h34 h42 h125)
    (fun h43 => t1352 ctx m h0 h7 h14 h28 h34 h43 h125)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))

theorem L231 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h125 : W125 m) : False :=
  t1353 ctx m h0 h7 h14 h28 h34 h125

theorem t1354 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h100 : W100 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L45 ctx (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h34 => Seeds.five37 (r1014 m) (Seeds.swap_last h28) (Seeds.swap_last h34) (Seeds.swap_first h7) (Seeds.swap_first h43) h182)
    (fun h35 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))

theorem t1355 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => t1354 ctx m h0 h7 h14 h28 h43 h100 h123 h182)
    (fun h101 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)

theorem t1356 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h81 : W81 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1808 m) h81 h181)
    (fun h182 => t1355 ctx m h0 h7 h14 h28 h43 h65 h123 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => ctx.cL140 m h0 h7 h43 h123 h185)

theorem t1357 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h43 : W43 m) (h65 : W65 m) (h98 : W98 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h127 => Seeds.five13 (r992 m) h127 (Seeds.swap_last h28) (Seeds.swap_last h35) (Seeds.swap_first h43) (Seeds.swap_first h98))
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit92 (r645 m) h0 (Seeds.swap_last h123) (Seeds.swap_last h130) (Seeds.swap_first h28) h65 (Seeds.swap_last h14))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1358 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) (h181 : W181 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L45 ctx (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t1357 ctx m h0 h14 h28 h35 h43 h65 h98 h123 h181)

theorem t1359 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => t1358 ctx m h0 h7 h14 h28 h43 h65 h82 h98 h123 h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => ctx.cL140 m h0 h7 h43 h123 h185)

theorem t1360 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t1359 ctx m h0 h7 h14 h28 h43 h65 h82 h98 h123)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2528 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => Seeds.five7 (r3686 m) (Seeds.swap_first h101) (Seeds.swap_first h82) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t1361 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h81 => t1356 ctx m h0 h7 h14 h28 h43 h65 h81 h123)
    (fun h82 => t1360 ctx m h0 h7 h14 h28 h43 h65 h82 h123)
    (fun h83 => ctx.cL145 m h0 h7 h28 h83 h123)

theorem t1362 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => ctx.cK63 (r126 m) h7 h0 h61 h28 h123)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1361 ctx m h0 h7 h14 h28 h43 h65 h123)

theorem L17 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h43 : W43 m) (h123 : W123 m) : False :=
  t1362 ctx m h0 h7 h14 h28 h43 h123

theorem t1363 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L45 ctx (r746 m) (Seeds.swap_last (Seeds.swap_first h0)) h33 h28 h14 h7 (Seeds.swap_first h123))
    (fun h34 => Seeds.unit6 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h34)))
    (fun h35 => ctx.cL20 (r3008 m) (Seeds.swap_first h28) (Seeds.swap_last h47) (Seeds.swap_last h35))

theorem L90 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h47 : W47 m) (h123 : W123 m) : False :=
  t1363 ctx m h0 h7 h14 h28 h47 h123

theorem t1364 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h69 : W69 m) (h79 : W79 m) (h101 : W101 m) (h123 : W123 m) : False :=
  branch23 m
    (fun h138 => ctx.cL24 m h0 h7 h28 h34 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.six49 (r1044 m) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h123))
    (fun h141 => ctx.cL163 (r3726 m) (Seeds.swap_first h34) (Seeds.swap_first h14) (Seeds.swap_last h141) h28 h7)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1365 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h34 : W34 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => ctx.cL12 (r3600 m) (Seeds.swap_first h14) (Seeds.swap_first h34) (Seeds.swap_first h98) h28)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r3972 m) (Seeds.swap_first h100) (Seeds.swap_last (Seeds.swap_first h34)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h101 => t1364 ctx m h0 h7 h14 h28 h34 h69 h79 h101 h123)

theorem t1366 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h140 : W140 m) : False :=
  branch7 m
    (fun h42 => Seeds.six4 (r1110 m) (Seeds.swap_last h140) h127 (Seeds.swap_last h35) (Seeds.swap_last h98) (Seeds.swap_first h42) (Seeds.swap_first h0) h14)
    (fun h43 => L17 ctx m h0 h7 h14 h28 h43 h123)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h47 => L90 ctx m h0 h7 h14 h28 h47 h123)

theorem t1367 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch23 m
    (fun h138 => Seeds.five21 (r12 m) h0 h69 h79 (Seeds.swap_last h138) h159)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => t1366 ctx m h0 h7 h14 h28 h35 h98 h123 h127 h140)
    (fun h141 => Seeds.unit59 (r1896 m) h35 h141 (Seeds.swap_last h14) (Seeds.swap_last h123) (Seeds.swap_first h79))
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1368 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r2906 m) (Seeds.swap_first h79) (Seeds.swap_first h28) (Seeds.swap_last h98) h156 (Seeds.swap_first h35))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => ctx.cL160 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h28) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => t1367 ctx m h0 h7 h14 h28 h35 h69 h79 h98 h123 h127 h159)
    (fun h160 => ctx.cL128 m h0 h7 h28 h123 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t1369 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL152 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h7) (Seeds.swap_last h28))
    (fun h127 => t1368 ctx m h0 h7 h14 h28 h35 h69 h79 h98 h123 h127 h185)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit92 (r645 m) h0 (Seeds.swap_last h123) (Seeds.swap_last h130) (Seeds.swap_first h28) h65 (Seeds.swap_last h14))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1370 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five36 (r2304 m) (Seeds.swap_first h123) (Seeds.swap_last h35) h181 h14 h79)
    (fun h182 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => t1369 ctx m h0 h7 h14 h28 h35 h65 h69 h79 h98 h123 h185)

theorem t1371 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t1370 ctx m h0 h7 h14 h28 h35 h65 h69 h79 h98 h123)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => ctx.cL8 (r2640 m) h35 (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last h28))

theorem t1372 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h79 : W79 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L45 ctx m h0 h7 h14 h28 h33 h69)
    (fun h34 => t1365 ctx m h0 h7 h14 h28 h34 h65 h69 h79 h123)
    (fun h35 => t1371 ctx m h0 h7 h14 h28 h35 h65 h69 h79 h123)

theorem t1373 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h123 : W123 m) (h127 : W127 m) (h140 : W140 m) (h159 : W159 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit80 (r2922 m) (Seeds.swap_last h123) (Seeds.swap_last h140) h0 (Seeds.swap_first h159) (Seeds.swap_last h82) (Seeds.swap_first h97))
    (fun h98 => Seeds.six4 (r1110 m) (Seeds.swap_last h140) h127 (Seeds.swap_last h35) (Seeds.swap_last h98) (Seeds.swap_first h42) (Seeds.swap_first h0) h14)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2528 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => Seeds.five7 (r3686 m) (Seeds.swap_first h101) (Seeds.swap_first h82) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h0))

theorem t1374 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h123 : W123 m) (h127 : W127 m) (h140 : W140 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.five0 (r314 m) (Seeds.swap_last h42) h7 (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_first h123))
    (fun h157 => Seeds.unit0 (r1094 m) h28 (Seeds.swap_last h157))
    (fun h158 => Seeds.unit0 (r1232 m) h140 h158)
    (fun h159 => t1373 ctx m h0 h7 h14 h28 h35 h42 h65 h82 h123 h127 h140 h159)
    (fun h160 => ctx.cL128 m h0 h7 h28 h123 h160)
    (fun h161 => Seeds.unit0 (r3392 m) h161 h185)

theorem t1375 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h82 : W82 m) (h123 : W123 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL6 (r1992 m) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h42) (Seeds.swap_first h35))
    (fun h139 => Seeds.unit111 (r1387 m) (Seeds.swap_last (Seeds.swap_first h0)) h7 h65 (Seeds.swap_last h139) (Seeds.swap_last h35) (Seeds.swap_first h82))
    (fun h140 => t1374 ctx m h0 h7 h14 h28 h35 h42 h65 h82 h123 h127 h140 h185)
    (fun h141 => Seeds.five13 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h141) (Seeds.swap_first h42) (Seeds.swap_last h82) h14)
    (fun h142 => Seeds.unit6 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t1376 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL152 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h7) (Seeds.swap_last h28))
    (fun h127 => t1375 ctx m h0 h7 h14 h28 h35 h42 h65 h82 h123 h127 h185)
    (fun h128 => Seeds.unit6 (r486 m) h14 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit92 (r645 m) h0 (Seeds.swap_last h123) (Seeds.swap_last h130) (Seeds.swap_first h28) h65 (Seeds.swap_last h14))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t1377 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.five35 (r3270 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h181) (Seeds.swap_first h42) (Seeds.swap_last h82) h14)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r109 m) (Seeds.swap_last (Seeds.swap_first h184)) h0 (Seeds.swap_first h65) h14 h28)
    (fun h185 => t1376 ctx m h0 h7 h14 h28 h35 h42 h65 h69 h82 h123 h185)

theorem t1378 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch7 m
    (fun h42 => t1377 ctx m h0 h7 h14 h28 h35 h42 h65 h69 h82 h123)
    (fun h43 => L17 ctx m h0 h7 h14 h28 h43 h123)
    (fun h44 => Seeds.unit0 (r516 m) (Seeds.swap_last h14) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => L90 ctx m h0 h7 h14 h28 h47 h123)

theorem t1379 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h28 : W28 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h123 : W123 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r4219 m) (Seeds.swap_last h31) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => L45 ctx m h0 h7 h14 h28 h33 h69)
    (fun h34 => Seeds.unit66 (r2457 m) (Seeds.swap_last h34) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h35 => t1378 ctx m h0 h7 h14 h28 h35 h65 h69 h82 h123)

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L87 ctx, L300 ctx, L45 ctx, t1336 ctx, L231 ctx, L17 ctx, L90 ctx, t1372 ctx, t1379 ctx⟩

end SevenDirections.Checked.B16
