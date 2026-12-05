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

/-! Conditional deductions for the seven-point chord proof, block 24. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B23

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL12 : ∀ m : Model G, W0 m → W7 m → W42 m → W142 m → False
  cL11 : ∀ m : Model G, W0 m → W8 m → W47 m → W125 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL160 : ∀ m : Model G, W0 m → W7 m → W45 m → W142 m → W159 m → False
  cL163 : ∀ m : Model G, W0 m → W7 m → W47 m → W128 m → W141 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL45 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W33 m → W69 m → False
  cL260 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W123 m → W156 m → False
  cL117 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W47 m → W181 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL37 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W43 m → W185 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  ct1842 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W79 m → W96 m → False
  ct1858 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W79 m → W96 m → False
  ct1859 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W63 m → W66 m → W79 m → W96 m → W127 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL138 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W79 m → W96 m → False
  cL278 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W96 m → W125 m → False
  cL305 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W83 m → False
  cL42 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W43 m → W123 m → False
  cL254 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W123 m → False

theorem t1860 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h45 => ctx.ct1859 m h0 h7 h16 h26 h35 h45 h63 h66 h79 h96 h127)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1861 (ctx : Inputs G) (m : Model G) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit60 (r1341 m) h26 (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.six19 (r86 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h120) h26 (Seeds.swap_last h79) h16 (Seeds.swap_first h63))
    (fun h185 => ctx.cL143 (r3960 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last h26) h120)

theorem t1862 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => t1861 ctx m h16 h26 h35 h63 h66 h79 h96 h120 h142)
    (fun h143 => Seeds.unit107 (r3577 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_first h26) h143 (Seeds.swap_last (Seeds.swap_first h63)))

theorem t1863 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch20 m
    (fun h120 => t1862 ctx m h0 h16 h26 h35 h63 h66 h79 h96 h120)
    (fun h121 => Seeds.six14 (r2600 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h96) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six52 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h63) h66 (Seeds.swap_first h129) h26 (Seeds.swap_last h7) h96)

theorem t1864 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.unit107 (r656 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_last h7) h96 h16)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six4 (r3396 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h26) (Seeds.swap_last h7))

theorem t1865 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => ctx.cL37 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) h130 (Seeds.swap_first h7) (Seeds.swap_first h0) (Seeds.swap_last h96))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1864 ctx m h0 h7 h16 h26 h63 h66 h79 h96 h130 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit107 (r3577 m) (Seeds.swap_first h35) (Seeds.swap_last h66) (Seeds.swap_first h26) h143 (Seeds.swap_last (Seeds.swap_first h63)))

theorem t1866 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => t1860 ctx m h0 h7 h16 h26 h35 h63 h66 h79 h96 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1863 ctx m h0 h7 h16 h26 h35 h63 h66 h79 h96 h129)
    (fun h130 => t1865 ctx m h0 h7 h16 h26 h35 h63 h66 h79 h96 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1867 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h184 : W184 m) : False :=
  branch20 m
    (fun h120 => Seeds.six19 (r86 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last h120) h26 (Seeds.swap_last h79) h16 (Seeds.swap_first h63))
    (fun h121 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit92 (r1365 m) (Seeds.swap_first h0) (Seeds.swap_last h63) (Seeds.swap_last h70) (Seeds.swap_first h26) h125 (Seeds.swap_last h16))

theorem t1868 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch7 m
    (fun h42 => Seeds.five37 (r416 m) h96 h42 h70 h35 (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.six54 (r3722 m) h7 (Seeds.swap_first h44) (Seeds.swap_first h70) (Seeds.swap_last h79) (Seeds.swap_last h120) h26 (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h16))
    (fun h45 => Seeds.six8 (r1812 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h45) h96 (Seeds.swap_first h26) (Seeds.swap_last h142))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1869 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.five37 (r1886 m) (Seeds.swap_last h142) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h127) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1868 ctx m h7 h16 h26 h35 h70 h79 h96 h120 h129 h142)
    (fun h130 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1870 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => t1869 ctx m h7 h16 h26 h35 h70 h79 h96 h120 h142)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1871 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t1870 ctx m h0 h7 h16 h26 h35 h70 h79 h96 h120 h185)
    (fun h121 => Seeds.unit107 (r1431 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit92 (r1365 m) (Seeds.swap_first h0) (Seeds.swap_last h63) (Seeds.swap_last h70) (Seeds.swap_first h26) h125 (Seeds.swap_last h16))

theorem t1872 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => t1867 ctx m h0 h7 h16 h26 h63 h70 h79 h184)
    (fun h185 => t1871 ctx m h0 h7 h16 h26 h35 h63 h70 h79 h96 h185)

theorem t1873 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch11 m
    (fun h66 => t1866 ctx m h0 h7 h16 h26 h35 h63 h66 h79 h96)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => t1872 ctx m h0 h7 h16 h26 h35 h63 h70 h79 h96)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1874 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => ctx.cL20 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h158 => ctx.cL20 (r1284 m) (Seeds.swap_last h158) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h159 => ctx.cL3 (r2598 m) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h42))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit52 (r410 m) (Seeds.swap_last h26) h96 h35 (Seeds.swap_last h161))

theorem t1875 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2239 m) (Seeds.swap_first h120) (Seeds.swap_last h42) (Seeds.swap_last h79) (Seeds.swap_last h64))
    (fun h121 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1874 ctx m h0 h7 h26 h35 h42 h64 h96 h125)

theorem t1876 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => Seeds.six38 (r438 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h7) (Seeds.swap_last h129) h96 (Seeds.swap_first h16) (Seeds.swap_first h64) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.six43 (r438 m) h26 (Seeds.swap_first h70) (Seeds.swap_first h35) (Seeds.swap_last h44) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h129))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1877 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cK55 (r438 m) (Seeds.swap_last h79) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => t1876 ctx m h0 h7 h16 h26 h35 h44 h64 h79 h96 h129 h142)
    (fun h143 => ctx.cK54 (r438 m) (Seeds.swap_last h79) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_first h16) (Seeds.swap_last h143))

theorem t1878 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h44 : W44 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch21 m
    (fun h126 => Seeds.five35 (r1712 m) (Seeds.swap_first h126) (Seeds.swap_last h64) (Seeds.swap_last h16) (Seeds.swap_first h79) (Seeds.swap_first h44))
    (fun h127 => Seeds.unit66 (r1489 m) h127 h96 (Seeds.swap_last h44) (Seeds.swap_last h16))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1877 ctx m h0 h7 h16 h26 h35 h44 h64 h79 h96 h129)
    (fun h130 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1879 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six25 (r852 m) (Seeds.swap_first h7) h64 h120 h26 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h66)))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL66 (r1980 m) h182 (Seeds.swap_last h69) (Seeds.swap_first h79) (Seeds.swap_first h158) (Seeds.swap_first h35))
    (fun h70 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1880 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t1879 ctx m h0 h7 h16 h26 h35 h64 h79 h96 h120 h158 h182)
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => ctx.cL20 (r4046 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h158) (Seeds.swap_first h120))
    (fun h185 => ctx.cL20 (r4166 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h120)))

theorem t1881 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h121 : W121 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.five20 (r3770 m) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h182) (Seeds.swap_last h121) h7)
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit98 (r2573 m) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h158) h35 (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h45))

theorem t1882 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => t1880 ctx m h0 h7 h16 h26 h35 h64 h79 h96 h120 h158)
    (fun h121 => t1881 ctx m h7 h16 h35 h45 h64 h79 h96 h121 h158)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit98 (r1001 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_last h45) h125 (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h96)))

theorem t1883 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch26 m
    (fun h156 => ctx.cL6 (r1154 m) (Seeds.swap_last h45) h156 h96 (Seeds.swap_first h64))
    (fun h157 => Seeds.unit0 (r1088 m) h45 h157)
    (fun h158 => t1882 ctx m h0 h7 h16 h26 h35 h45 h64 h79 h96 h158)
    (fun h159 => Seeds.six11 (r2600 m) (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h159) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit52 (r410 m) (Seeds.swap_last h26) h96 h35 (Seeds.swap_last h161))

theorem t1884 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch7 m
    (fun h42 => t1875 ctx m h0 h7 h26 h35 h42 h64 h79 h96)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t1878 ctx m h0 h7 h16 h26 h35 h44 h64 h79 h96)
    (fun h45 => t1883 ctx m h0 h7 h16 h26 h35 h45 h64 h79 h96)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1885 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h35 : W35 m) (h45 : W45 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => ctx.cL243 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_first h181) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h182 => Seeds.six57 (r1760 m) (Seeds.swap_first h7) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h129) (Seeds.swap_last h45) (Seeds.swap_last h35) (Seeds.swap_first h120) h182 (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_first h0))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.five18 (r152 m) h66 h96 h184 (Seeds.swap_first h120) (Seeds.swap_first h158))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1886 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h158 : W158 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit66 (r1119 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h79) (Seeds.swap_first h44))
    (fun h45 => t1885 ctx m h0 h7 h16 h35 h45 h65 h66 h79 h96 h120 h129 h143 h158)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1887 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit111 (r4209 m) (Seeds.swap_first h35) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h66) (Seeds.swap_first h120))
    (fun h157 => Seeds.six0 (r62 m) h7 (Seeds.swap_last h66) (Seeds.swap_last h120) (Seeds.swap_last h157) h96 h26 (Seeds.swap_first h129))
    (fun h158 => t1886 ctx m h0 h7 h16 h26 h35 h65 h66 h79 h96 h120 h129 h143 h158)
    (fun h159 => ctx.cL11 (r3392 m) h143 (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h96) (Seeds.swap_last h129))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit52 (r410 m) (Seeds.swap_last h26) h96 h35 (Seeds.swap_last h161))

theorem t1888 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit66 (r61 m) (Seeds.swap_first h70) (Seeds.swap_last h120) h156 (Seeds.swap_first h35))
    (fun h157 => Seeds.six6 (r2402 m) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h143)) h184 (Seeds.swap_last h65) (Seeds.swap_first h120) (Seeds.swap_first h7) h157)
    (fun h158 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => ctx.cL11 (r3392 m) h143 (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_first h96) (Seeds.swap_last h129))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit52 (r410 m) (Seeds.swap_last h26) h96 h35 (Seeds.swap_last h161))

theorem t1889 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => ctx.cL243 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_first h181) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => t1888 ctx m h7 h26 h35 h65 h70 h96 h120 h129 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1890 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => t1887 ctx m h0 h7 h16 h26 h35 h65 h66 h79 h96 h120 h129 h143)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => t1889 ctx m h0 h7 h16 h26 h35 h65 h70 h79 h96 h120 h129 h143)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1891 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h127 => Seeds.five32 (r2528 m) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h127) (Seeds.swap_last h143) (Seeds.swap_first h16))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1890 ctx m h0 h7 h16 h26 h35 h65 h79 h96 h120 h129 h143)
    (fun h130 => ctx.cL270 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1892 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h120 : W120 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h142 => Seeds.five37 (r1560 m) (Seeds.swap_first h7) h142 (Seeds.swap_last h65) h79 (Seeds.swap_last h35))
    (fun h143 => t1891 ctx m h0 h7 h16 h26 h35 h65 h79 h96 h120 h143)

theorem t1893 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) (h121 : W121 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => ctx.cL243 (r2528 m) h65 (Seeds.swap_first h96) (Seeds.swap_first h181) (Seeds.swap_last h0) (Seeds.swap_first h16))
    (fun h182 => Seeds.five21 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_first h7) h121 (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.unit60 (r613 m) h16 (Seeds.swap_last h121) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit107 (r1431 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26))

theorem t1894 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h65 : W65 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch20 m
    (fun h120 => t1892 ctx m h0 h7 h16 h26 h35 h65 h79 h96 h120)
    (fun h121 => t1893 ctx m h0 h7 h16 h26 h65 h79 h96 h121)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1895 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1873 ctx m h0 h7 h16 h26 h35 h63 h79 h96)
    (fun h64 => t1884 ctx m h0 h7 h16 h26 h35 h64 h79 h96)
    (fun h65 => t1894 ctx m h0 h7 h16 h26 h35 h65 h79 h96)

theorem t1896 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.ct1842 m h0 h7 h16 h26 h32 h79 h96)
    (fun h33 => ctx.ct1858 m h0 h7 h16 h26 h33 h79 h96)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1895 ctx m h0 h7 h16 h26 h35 h79 h96)

theorem L138 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h79 : W79 m) (h96 : W96 m) : False :=
  t1896 ctx m h0 h7 h16 h26 h79 h96

theorem t1897 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.six52 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h63) h66 (Seeds.swap_first h129) h26 (Seeds.swap_last h7) h96)
    (fun h130 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1898 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.cL117 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h66) (Seeds.swap_first h16) (Seeds.swap_first h81) h125)
    (fun h33 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1897 ctx m h0 h7 h16 h26 h35 h42 h63 h66 h96 h125 h182)

theorem t1899 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h66 : W66 m) (h81 : W81 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => ctx.cL117 (r530 m) (Seeds.swap_last h32) (Seeds.swap_last h96) (Seeds.swap_last h66) (Seeds.swap_first h16) (Seeds.swap_first h81) h125)
    (fun h33 => Seeds.six19 (r1730 m) h47 (Seeds.swap_first h33) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t1900 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t1898 ctx m h0 h7 h16 h26 h42 h63 h66 h81 h96 h125 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t1899 ctx m h0 h7 h16 h26 h47 h66 h81 h96 h125)

theorem t1901 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L138 ctx m h0 h7 h16 h26 h79 h96)
    (fun h80 => Seeds.six25 (r2184 m) h66 h80 (Seeds.swap_first h96) h182 (Seeds.swap_first h63) h7)
    (fun h81 => t1900 ctx m h0 h7 h16 h26 h63 h66 h81 h96 h125 h182)
    (fun h82 => ctx.cL20 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => ctx.cL74 (r3924 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1902 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.six52 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h63) h66 (Seeds.swap_first h129) h26 (Seeds.swap_last h7) h96)
    (fun h130 => Seeds.unit61 (r1414 m) (Seeds.swap_first h130) (Seeds.swap_last h33) h16 (Seeds.swap_last h66) (Seeds.swap_first h96))
    (fun h131 => Seeds.unit6 (r3440 m) (Seeds.swap_last h185) (Seeds.swap_first h125) (Seeds.swap_first h131))

theorem t1903 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h80 : W80 m) (h96 : W96 m) (h139 : W139 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r1286 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r482 m) h44 h80)
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1904 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit107 (r681 m) h185 (Seeds.swap_first h138) h66 (Seeds.swap_last h26) (Seeds.swap_first h16))
    (fun h139 => t1903 ctx m h0 h16 h26 h35 h80 h96 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six35 (r3252 m) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h63)) h35 h66 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h7) (Seeds.swap_last h80))
    (fun h142 => Seeds.unit6 (r506 m) h80 h7 (Seeds.swap_first h142))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1905 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h81 : W81 m) (h96 : W96 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch7 m
    (fun h42 => ctx.cL12 m h0 h7 h42 h142)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => ctx.cL219 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 h63 h0 h185 (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1906 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h81 : W81 m) (h96 : W96 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit107 (r681 m) h185 (Seeds.swap_first h138) h66 (Seeds.swap_last h26) (Seeds.swap_first h16))
    (fun h139 => Seeds.unit59 (r1902 m) (Seeds.swap_last h35) h81 (Seeds.swap_last h16) (Seeds.swap_last h63) (Seeds.swap_first h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => t1905 ctx m h0 h7 h16 h26 h35 h63 h81 h96 h142 h185)
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1907 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L138 ctx m h0 h7 h16 h26 h79 h96)
    (fun h80 => t1904 ctx m h0 h7 h16 h26 h35 h63 h66 h80 h96 h185)
    (fun h81 => t1906 ctx m h0 h7 h16 h26 h35 h63 h66 h81 h96 h185)
    (fun h82 => ctx.cL20 (r2222 m) (Seeds.swap_first h96) (Seeds.swap_first h63) (Seeds.swap_first h82))
    (fun h83 => Seeds.unit0 (r3374 m) h83 (Seeds.swap_last h185))

theorem t1908 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h33 => t1902 ctx m h0 h7 h16 h26 h33 h63 h66 h96 h125 h185)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1907 ctx m h0 h7 h16 h26 h35 h63 h66 h96 h185)

theorem t1909 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => ctx.cL20 (r326 m) (Seeds.swap_last h96) h66 (Seeds.swap_first h181))
    (fun h182 => t1901 ctx m h0 h7 h16 h26 h63 h66 h96 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => t1908 ctx m h0 h7 h16 h26 h63 h66 h96 h125 h185)

theorem t1910 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h63 : W63 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch11 m
    (fun h66 => t1909 ctx m h0 h7 h16 h26 h63 h66 h96 h125)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit92 (r1365 m) (Seeds.swap_first h0) (Seeds.swap_last h63) (Seeds.swap_last h70) (Seeds.swap_first h26) h125 (Seeds.swap_last h16))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1911 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h64 : W64 m) (h66 : W66 m) (h96 : W96 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit111 (r1322 m) h45 h161 h96 h127 h7 (Seeds.swap_last h182))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.six1 (r86 m) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h129) h32 h7 (Seeds.swap_last h96) (Seeds.swap_last h66))
    (fun h130 => ctx.cL121 m h0 h7 h16 h26 h64 h130)
    (fun h131 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1912 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.six87 m h161 h32 h16 h42 h64 h182 h80 h66 h7)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => t1911 ctx m h0 h7 h16 h26 h32 h45 h64 h66 h96 h125 h161 h182)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1913 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => ctx.cL20 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t1912 ctx m h0 h7 h16 h26 h32 h64 h66 h80 h96 h125 h161 h182)

theorem t1914 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h158 : W158 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit52 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) h35 (Seeds.swap_first h158) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.six35 (r246 m) (Seeds.swap_last h80) h35 h125 h158 (Seeds.swap_last h0) h16 h45)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit52 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h26) (Seeds.swap_first h47))

theorem t1915 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => ctx.cL165 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) h157 (Seeds.swap_last (Seeds.swap_first h80)) h7)
    (fun h158 => t1914 ctx m h0 h7 h16 h26 h35 h80 h96 h125 h158 h182)
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit52 (r410 m) (Seeds.swap_last h26) h96 h35 (Seeds.swap_last h161))

theorem t1916 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h66 : W66 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t1913 ctx m h0 h7 h16 h26 h32 h64 h66 h80 h96 h125 h182)
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1915 ctx m h0 h7 h16 h26 h35 h64 h80 h96 h125 h182)

theorem t1917 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch23 m
    (fun h138 => Seeds.five3 (r2912 m) h96 h42 (Seeds.swap_first h138) h69)
    (fun h139 => Seeds.six5 (r1286 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six11 (r368 m) (Seeds.swap_first h125) (Seeds.swap_first h141) (Seeds.swap_first h69) h26 (Seeds.swap_last h7) (Seeds.swap_first h64))
    (fun h142 => Seeds.unit0 (r1952 m) h142 h182)
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1918 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t1917 ctx m h0 h7 h16 h26 h32 h42 h64 h69 h80 h96 h125 h182)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => ctx.cL140 (r3014 m) (Seeds.swap_first h45) (Seeds.swap_first h26) (Seeds.swap_first h125) h32 (Seeds.swap_first h69))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1919 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h35 : W35 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.five13 (r1034 m) (Seeds.swap_last h156) (Seeds.swap_last (Seeds.swap_first h0)) h125 h7 (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h157 => ctx.cL165 (r2642 m) h35 (Seeds.swap_last (Seeds.swap_first h96)) h157 (Seeds.swap_last (Seeds.swap_first h80)) h7)
    (fun h158 => ctx.cL160 (r1754 m) (Seeds.swap_last h69) h182 (Seeds.swap_last h125) (Seeds.swap_first h158) (Seeds.swap_last h26))
    (fun h159 => Seeds.unit0 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => Seeds.unit52 (r410 m) (Seeds.swap_last h26) h96 h35 (Seeds.swap_last h161))

theorem t1920 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => t1918 ctx m h0 h7 h16 h26 h32 h64 h69 h80 h96 h125 h182)
    (fun h33 => Seeds.five13 (r2364 m) (Seeds.swap_last (Seeds.swap_first h33)) h125 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h64)) h7)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1919 ctx m h0 h7 h26 h35 h64 h69 h80 h96 h125 h182)

theorem t1921 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h80 : W80 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => t1916 ctx m h0 h7 h16 h26 h64 h66 h80 h96 h125 h182)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t1920 ctx m h0 h7 h16 h26 h64 h69 h80 h96 h125 h182)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1922 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h96 : W96 m) (h125 : W125 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L138 ctx m h0 h7 h16 h26 h79 h96)
    (fun h80 => t1921 ctx m h0 h7 h16 h26 h64 h80 h96 h125 h182)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => ctx.cL152 (r4130 m) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t1923 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => t1922 ctx m h0 h7 h16 h26 h64 h96 h125 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t1924 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h96 : W96 m) (h125 : W125 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1910 ctx m h0 h7 h16 h26 h63 h96 h125)
    (fun h64 => t1923 ctx m h0 h7 h16 h26 h64 h96 h125)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem L278 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h96 : W96 m) (h125 : W125 m) : False :=
  t1924 ctx m h0 h7 h16 h26 h96 h125

theorem t1925 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h83 : W83 m) (h138 : W138 m) : False :=
  branch16 m
    (fun h96 => ctx.cL140 (r924 m) (Seeds.swap_last h138) (Seeds.swap_last h16) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => ctx.cL41 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_last h98) (Seeds.swap_last h7) (Seeds.swap_last h27) (Seeds.swap_first h16))
    (fun h99 => ctx.cL260 (r2952 m) (Seeds.swap_last (Seeds.swap_first h43)) h83 (Seeds.swap_first h99) (Seeds.swap_last h7) (Seeds.swap_first h16) h0)
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit0 (r3420 m) (Seeds.swap_last h83) (Seeds.swap_last h101))

theorem t1926 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h83 : W83 m) : False :=
  branch23 m
    (fun h138 => t1925 ctx m h0 h7 h16 h27 h43 h83 h138)
    (fun h139 => ctx.cK63 (r3366 m) h83 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r372 m) h43 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3360 m) h83 h143)

theorem L305 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h43 : W43 m) (h83 : W83 m) : False :=
  t1926 ctx m h0 h7 h16 h27 h43 h83

theorem t1927 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h65 : W65 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit60 (r4205 m) (Seeds.swap_last h96) h7 (Seeds.swap_first h123))
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => L305 ctx (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) (Seeds.swap_last h98) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1928 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r264 m) h61 h7 (Seeds.swap_first h123))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1927 ctx m h0 h7 h16 h28 h43 h65 h123)

theorem L42 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h43 : W43 m) (h123 : W123 m) : False :=
  t1928 ctx m h0 h7 h16 h28 h43 h123

theorem t1929 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => ctx.cL270 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_first h0) (Seeds.swap_last h65))
    (fun h139 => Seeds.six1 (r852 m) (Seeds.swap_last h97) (Seeds.swap_last h65) (Seeds.swap_first h0) h139 h33 h28)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL270 (r3914 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h185) (Seeds.swap_last h141) (Seeds.swap_last h67) (Seeds.swap_last (Seeds.swap_first h65)) h0)
    (fun h142 => ctx.cL163 (r3876 m) (Seeds.swap_first h142) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h67) h123 (Seeds.swap_first h0))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t1930 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL152 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h7) (Seeds.swap_last h28))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => t1929 ctx m h0 h16 h28 h33 h65 h67 h82 h97 h123 h130 h185)
    (fun h131 => Seeds.unit66 (r507 m) h28 (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t1931 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h35 : W35 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch21 m
    (fun h126 => ctx.cL152 (r1712 m) h123 (Seeds.swap_first h126) h185 (Seeds.swap_first h7) (Seeds.swap_last h28))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit0 (r1742 m) (Seeds.swap_last h123) (Seeds.swap_last h129))
    (fun h130 => Seeds.six6 (r1610 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h35)) h130 h123 (Seeds.swap_first h0) h28 h67)
    (fun h131 => Seeds.unit0 (r2646 m) h35 (Seeds.swap_last h131))

theorem t1932 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) (h185 : W185 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.five37 (r1598 m) h123 (Seeds.swap_first h7) (Seeds.swap_first h185) (Seeds.swap_last h65) (Seeds.swap_first h32))
    (fun h33 => t1930 ctx m h0 h7 h16 h28 h33 h65 h67 h82 h97 h123 h185)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1931 ctx m h0 h7 h16 h28 h35 h65 h67 h123 h185)

theorem t1933 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h82 : W82 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1718 m) h123 (Seeds.swap_last h180))
    (fun h181 => ctx.cL11 (r320 m) (Seeds.swap_last h67) h97 (Seeds.swap_first h28) h181)
    (fun h182 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => ctx.cL45 (r3248 m) (Seeds.swap_first h65) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h185 => t1932 ctx m h0 h7 h16 h28 h65 h67 h82 h97 h123 h185)

theorem t1934 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => ctx.cL152 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h82 => t1933 ctx m h0 h7 h16 h28 h65 h67 h82 h97 h123)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1935 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h98 : W98 m) (h123 : W123 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL152 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h16) (Seeds.swap_last h123) (Seeds.swap_first h28))
    (fun h82 => Seeds.six6 (r1832 m) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h82) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h67))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1936 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h65 : W65 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t1934 ctx m h0 h7 h16 h28 h65 h67 h97 h123)
    (fun h98 => t1935 ctx m h0 h7 h16 h28 h65 h67 h98 h123)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.five37 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h16)) h0 (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t1937 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h67 : W67 m) (h123 : W123 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1680 m) h63 h123)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t1936 ctx m h0 h7 h16 h28 h65 h67 h123)

theorem L254 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h67 : W67 m) (h123 : W123 m) : False :=
  t1937 ctx m h0 h7 h16 h28 h67 h123

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L138 ctx, L278 ctx, L305 ctx, L42 ctx, L254 ctx⟩

end SevenDirections.Checked.B23
