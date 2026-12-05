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

/-! Conditional deductions for the seven-point chord proof, block 23. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B22

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL36 : ∀ m : Model G, W0 m → W8 m → W131 m → W143 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL300 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W157 m → False
  cL231 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W34 m → W125 m → False
  cL49 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W79 m → W120 m → False
  cL214 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W70 m → W181 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  ct1783 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W45 m → W64 m → W130 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  ct1842 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W32 m → W79 m → W96 m → False
  ct1848 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W44 m → W70 m → W96 m → W126 m → False
  ct1858 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W79 m → W96 m → False
  ct1859 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W35 m → W45 m → W63 m → W66 m → W79 m → W96 m → W127 m → False

theorem t1784 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h125 : W125 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch30 m
    (fun h180 => Seeds.six82 (r1976 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => ctx.cL152 (r3078 m) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_first h130))
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => Seeds.six11 (r1224 m) (Seeds.swap_first h80) (Seeds.swap_first h185) h26 (Seeds.swap_last h16) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t1785 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch20 m
    (fun h120 => ctx.cL165 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h31) h120 h64)
    (fun h121 => ctx.cL143 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_first h31) (Seeds.swap_first h7) (Seeds.swap_last h47))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1784 ctx m h0 h7 h16 h26 h31 h47 h64 h80 h125 h130 h139)

theorem t1786 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h100 : W100 m) (h130 : W130 m) (h139 : W139 m) (h158 : W158 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h121 => Seeds.unit66 (r13 m) (Seeds.swap_first h100) h121 h139 (Seeds.swap_first h47))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL143 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h130)) h125 (Seeds.swap_last (Seeds.swap_first h47)) h7)

theorem t1787 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h80 : W80 m) (h100 : W100 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => t1786 ctx m h0 h7 h26 h33 h47 h100 h130 h139 h158)
    (fun h159 => Seeds.five34 (r132 m) h0 h80 h33 (Seeds.swap_first h47) h159)
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1788 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit61 (r2809 m) (Seeds.swap_last h26) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h47) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r1112 m) h139 h130 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => ctx.cL6 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33) (Seeds.swap_first h130))
    (fun h100 => t1787 ctx m h0 h7 h26 h33 h47 h80 h100 h130 h139)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1789 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1785 ctx m h0 h7 h16 h26 h31 h47 h64 h80 h130 h139)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => t1788 ctx m h0 h7 h16 h26 h33 h47 h64 h80 h130 h139)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t1790 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h82 : W82 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit61 (r2809 m) (Seeds.swap_last h26) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h47) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.five21 (r1112 m) h139 h130 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h98)))
    (fun h99 => ctx.cL8 (r4080 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))
    (fun h100 => ctx.cL14 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h64) (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1791 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h82 : W82 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL300 (r1488 m) (Seeds.swap_last (Seeds.swap_first h7)) h64 h82 h0 h26 h31)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => t1790 ctx m h0 h16 h26 h33 h47 h64 h82 h130 h139)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t1792 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) (h139 : W139 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cK55 (r3360 m) h47 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last h7) (Seeds.swap_first h16))
    (fun h80 => t1789 ctx m h0 h7 h16 h26 h47 h64 h80 h130 h139)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => t1791 ctx m h0 h7 h16 h26 h47 h64 h82 h130 h139)
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1793 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h125 : W125 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.six82 (r1976 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h0) (Seeds.swap_first h7) (Seeds.swap_last h180) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h31)))
    (fun h181 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit59 (r829 m) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h0) (Seeds.swap_first h125) h16 h26)
    (fun h185 => ctx.cL276 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t1794 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => ctx.cL143 (r2312 m) (Seeds.swap_first h121) (Seeds.swap_last h130) (Seeds.swap_first h31) (Seeds.swap_first h7) (Seeds.swap_last h47))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1793 ctx m h0 h7 h16 h26 h31 h47 h64 h79 h125 h130)

theorem t1795 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h100 : W100 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.six67 (r3722 m) (Seeds.swap_last h66) (Seeds.swap_first h16) h64 (Seeds.swap_last h33) (Seeds.swap_first h100) (Seeds.swap_first h0) (Seeds.swap_last h157))
    (fun h158 => Seeds.six67 (r2714 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h100) (Seeds.swap_last h7) (Seeds.swap_first h158) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => Seeds.five36 (r176 m) h79 h0 h47 (Seeds.swap_first h121) (Seeds.swap_last h160))
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1796 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h66 : W66 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit61 (r2809 m) (Seeds.swap_last h26) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h47) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.six64 (r170 m) h79 h64 (Seeds.swap_last h98) h47 h26 (Seeds.swap_last h7))
    (fun h99 => ctx.cL20 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))
    (fun h100 => t1795 ctx m h0 h7 h16 h26 h33 h47 h64 h66 h79 h100 h121 h130 h141)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1797 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h121 : W121 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => t1796 ctx m h0 h7 h16 h26 h33 h47 h64 h66 h79 h121 h130 h141)
    (fun h67 => Seeds.six62 (r2964 m) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h130)) h47 (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h64) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five24 (r1854 m) (Seeds.swap_last h64) h69 (Seeds.swap_last h16) (Seeds.swap_last h47) (Seeds.swap_first h33))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1798 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => t1797 ctx m h0 h7 h16 h26 h33 h47 h64 h79 h121 h130 h141)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL143 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h130)) h125 (Seeds.swap_last (Seeds.swap_first h47)) h7)

theorem t1799 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h79 : W79 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1794 ctx m h0 h7 h16 h26 h31 h47 h64 h79 h130 h141)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => t1798 ctx m h0 h7 h16 h26 h33 h47 h64 h79 h130 h141)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t1800 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h64 : W64 m) (h69 : W69 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit60 (r1349 m) h141 h69 (Seeds.swap_first h99))
    (fun h100 => Seeds.unit80 (r452 m) (Seeds.swap_first h16) h69 (Seeds.swap_last (Seeds.swap_first h141)) h0 (Seeds.swap_first h100) h26)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1801 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch11 m
    (fun h66 => Seeds.six4 (r3278 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t1800 ctx m h0 h16 h26 h31 h64 h69 h80 h130 h141)
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1802 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h130 : W130 m) (h141 : W141 m) (h158 : W158 m) : False :=
  branch11 m
    (fun h66 => Seeds.six4 (r3278 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h66) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h141) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h67 => Seeds.unit66 (r1993 m) h0 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last (Seeds.swap_first h100)) h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.five24 (r1854 m) (Seeds.swap_last h64) h69 (Seeds.swap_last h16) (Seeds.swap_last h47) (Seeds.swap_first h33))
    (fun h70 => Seeds.unit0 (r1920 m) h70 h130)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1803 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h100 : W100 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.five21 (r512 m) h80 h64 h0 (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => t1802 ctx m h0 h7 h16 h26 h33 h47 h64 h80 h100 h130 h141 h158)
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1804 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit61 (r2809 m) (Seeds.swap_last h26) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h47) (Seeds.swap_last h16))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL20 (r3362 m) h47 (Seeds.swap_last (Seeds.swap_first h99)) (Seeds.swap_last h33))
    (fun h100 => t1803 ctx m h0 h7 h16 h26 h33 h47 h64 h80 h100 h130 h141)
    (fun h101 => Seeds.unit60 (r1345 m) h130 h64 (Seeds.swap_first h101))

theorem t1805 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h80 : W80 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1801 ctx m h0 h7 h16 h26 h31 h47 h64 h80 h130 h141)
    (fun h32 => Seeds.five3 (r726 m) h26 h32 h130 h64)
    (fun h33 => t1804 ctx m h0 h7 h16 h26 h33 h47 h64 h80 h130 h141)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => ctx.cL8 (r366 m) h26 (Seeds.swap_last h7) h47 h35)

theorem t1806 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t1799 ctx m h0 h7 h16 h26 h47 h64 h79 h130 h141)
    (fun h80 => t1805 ctx m h0 h7 h16 h26 h47 h64 h80 h130 h141)
    (fun h81 => Seeds.unit0 (r1860 m) (Seeds.swap_last h64) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit72 (r3500 m) (Seeds.swap_last (Seeds.swap_first h82)) h0 (Seeds.swap_first h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h83 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t1807 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h47 : W47 m) (h64 : W64 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit61 (r2094 m) (Seeds.swap_last h16) (Seeds.swap_first h7) (Seeds.swap_first h138) (Seeds.swap_last h47) (Seeds.swap_last h26))
    (fun h139 => t1792 ctx m h0 h7 h16 h26 h47 h64 h130 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1806 ctx m h0 h7 h16 h26 h47 h64 h130 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t1808 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit100 (r4176 m) (Seeds.swap_last h42) (Seeds.swap_first h64) (Seeds.swap_first h16) (Seeds.swap_first h130) (Seeds.swap_first h26))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => ctx.ct1783 m h0 h7 h16 h26 h45 h64 h130)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t1807 ctx m h0 h7 h16 h26 h47 h64 h130)

theorem L121 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h64 : W64 m) (h130 : W130 m) : False :=
  t1808 ctx m h0 h7 h16 h26 h64 h130

theorem t1809 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit66 (r145 m) h45 h181 (Seeds.swap_last h130) h16)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit111 (r2104 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h7)) h183 (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h184 => Seeds.unit61 (r2062 m) (Seeds.swap_first h184) (Seeds.swap_last h141) h130 (Seeds.swap_last h156) (Seeds.swap_first h45))
    (fun h185 => ctx.cL298 (r1838 m) h141 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h7)) h185 (Seeds.swap_first h61) (Seeds.swap_first h0))

theorem t1810 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t1809 ctx m h0 h7 h16 h31 h45 h61 h69 h120 h130 h141 h156)
    (fun h157 => ctx.cL243 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h69) (Seeds.swap_last h157) h26)
    (fun h158 => Seeds.unit6 (r1958 m) h130 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.unit6 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h159)))
    (fun h160 => ctx.cL70 (r870 m) h120 (Seeds.swap_first h0) (Seeds.swap_last h16) h160 h69)
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1811 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t1810 ctx m h0 h7 h16 h26 h31 h45 h61 h69 h120 h130 h141)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL243 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125) (Seeds.swap_last h26))

theorem t1812 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r2388 m) (Seeds.swap_last (Seeds.swap_first h26)) h138 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h69) h45)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1811 ctx m h0 h7 h16 h26 h31 h45 h61 h69 h130 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit100 (r585 m) h69 (Seeds.swap_last (Seeds.swap_first h143)) h61 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t1813 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => Seeds.five35 (r368 m) h42 (Seeds.swap_last h61) h16 (Seeds.swap_first h69) (Seeds.swap_first h130))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => t1812 ctx m h0 h7 h16 h26 h31 h45 h61 h69 h130)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit100 (r1899 m) h61 h47 h69 (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h26)))

theorem t1814 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h100 : W100 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.six5 (r1286 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit80 (r452 m) (Seeds.swap_first h16) h69 (Seeds.swap_last (Seeds.swap_first h141)) h0 (Seeds.swap_first h100) h26)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit66 (r489 m) h65 (Seeds.swap_first h143) (Seeds.swap_first h130) (Seeds.swap_first h69))

theorem t1815 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h80 : W80 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => ctx.cL231 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_last h26) (Seeds.swap_first h69) h99 (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h100 => t1814 ctx m h0 h7 h16 h26 h42 h65 h69 h80 h100 h130)
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1816 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL242 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h79) (Seeds.swap_first h69))
    (fun h80 => t1815 ctx m h0 h7 h16 h26 h31 h42 h65 h69 h80 h130 h185)
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => ctx.cL152 (r3744 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_first h130) (Seeds.swap_last h31) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h7))

theorem t1817 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit100 (r235 m) (Seeds.swap_first h16) (Seeds.swap_last h181) (Seeds.swap_last h42) h26 h130)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit100 (r1069 m) (Seeds.swap_first h26) (Seeds.swap_last h184) (Seeds.swap_first h42) h16 h65)
    (fun h185 => t1816 ctx m h0 h7 h16 h26 h31 h42 h65 h69 h130 h185)

theorem t1818 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t1817 ctx m h0 h7 h16 h26 h31 h42 h65 h69 h130)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => Seeds.five40 (r1934 m) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.five21 (r3240 m) (Seeds.swap_first h65) (Seeds.swap_last h7) h47 (Seeds.swap_first h31) (Seeds.swap_last h130))

theorem t1819 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h31 : W31 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1813 ctx m h0 h7 h16 h26 h31 h61 h69 h130)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => L121 ctx m h0 h7 h16 h26 h64 h130)
    (fun h65 => t1818 ctx m h0 h7 h16 h26 h31 h65 h69 h130)

theorem t1820 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h130 : W130 m) : False :=
  branch20 m
    (fun h120 => ctx.cL270 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h0) (Seeds.swap_last h130))
    (fun h121 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL243 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125) (Seeds.swap_last h26))

theorem t1821 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h98 : W98 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit111 (r4244 m) (Seeds.swap_first h130) (Seeds.swap_last h69) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit66 (r1255 m) (Seeds.swap_first h7) (Seeds.swap_first h98) (Seeds.swap_last (Seeds.swap_first h185)) h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit66 (r489 m) h65 (Seeds.swap_first h143) (Seeds.swap_first h130) (Seeds.swap_first h69))

theorem t1822 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) (h185 : W185 m) : False :=
  branch16 m
    (fun h96 => t1820 ctx m h0 h7 h16 h26 h42 h65 h69 h96 h130)
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t1821 ctx m h0 h7 h16 h42 h65 h69 h98 h130 h185)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit0 (r3368 m) h101 h185)

theorem t1823 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit100 (r235 m) (Seeds.swap_first h16) (Seeds.swap_last h181) (Seeds.swap_last h42) h26 h130)
    (fun h182 => Seeds.unit0 (r1958 m) h130 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit100 (r1069 m) (Seeds.swap_first h26) (Seeds.swap_last h184) (Seeds.swap_first h42) h16 h65)
    (fun h185 => t1822 ctx m h0 h7 h16 h26 h35 h42 h65 h69 h130 h185)

theorem t1824 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h42 : W42 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.five35 (r368 m) h42 (Seeds.swap_last h61) h16 (Seeds.swap_first h69) (Seeds.swap_first h130))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => L121 ctx m h0 h7 h16 h26 h64 h130)
    (fun h65 => t1823 ctx m h0 h7 h16 h26 h35 h42 h65 h69 h130)

theorem t1825 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h61 : W61 m) (h98 : W98 m) (h141 : W141 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => ctx.cL49 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_first h45) h0 (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => ctx.cL8 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => Seeds.unit72 (r3500 m) (Seeds.swap_last (Seeds.swap_first h82)) h0 (Seeds.swap_first h16) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h83 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t1826 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h61 : W61 m) (h120 : W120 m) (h141 : W141 m) (h156 : W156 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r374 m) h26 (Seeds.swap_last h97))
    (fun h98 => t1825 ctx m h0 h7 h16 h26 h35 h45 h61 h98 h141)
    (fun h99 => ctx.cL20 (r2642 m) h35 (Seeds.swap_last h99) (Seeds.swap_last h45))
    (fun h100 => Seeds.unit0 (r2676 m) (Seeds.swap_last h35) (Seeds.swap_last h100))
    (fun h101 => Seeds.unit92 (r601 m) h26 (Seeds.swap_last h156) h120 (Seeds.swap_first h101) h35 h7)

theorem t1827 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h120 : W120 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch26 m
    (fun h156 => t1826 ctx m h0 h7 h16 h26 h35 h45 h61 h120 h141 h156)
    (fun h157 => ctx.cL243 (r3870 m) (Seeds.swap_first h130) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h69) (Seeds.swap_last h157) h26)
    (fun h158 => Seeds.five13 (r2198 m) (Seeds.swap_first h61) h35 (Seeds.swap_last h26) (Seeds.swap_first h158) (Seeds.swap_first h45))
    (fun h159 => ctx.cL20 (r1952 m) h130 (Seeds.swap_last h141) (Seeds.swap_last h159))
    (fun h160 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))
    (fun h161 => ctx.cL36 (r24 m) (Seeds.swap_last h0) h26 h130 h161)

theorem t1828 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => t1827 ctx m h0 h7 h16 h26 h35 h45 h61 h69 h120 h130 h141)
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => ctx.cL243 (r1974 m) (Seeds.swap_last h130) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h125) (Seeds.swap_last h26))

theorem t1829 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h61 : W61 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r2388 m) (Seeds.swap_last (Seeds.swap_first h26)) h138 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h69) h45)
    (fun h139 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1828 ctx m h0 h7 h16 h26 h35 h45 h61 h69 h130 h141)
    (fun h142 => Seeds.unit0 (r1982 m) (Seeds.swap_last h130) (Seeds.swap_last h142))
    (fun h143 => Seeds.unit100 (r585 m) h69 (Seeds.swap_last (Seeds.swap_first h143)) h61 (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h130)))

theorem t1830 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t1829 ctx m h0 h7 h16 h26 h35 h45 h61 h69 h130)
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => L121 ctx m h0 h7 h16 h26 h64 h130)
    (fun h65 => Seeds.five40 (r1934 m) (Seeds.swap_last h69) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t1831 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch7 m
    (fun h42 => t1824 ctx m h0 h7 h16 h26 h35 h42 h69 h130)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h45 => t1830 ctx m h0 h7 h16 h26 h35 h45 h69 h130)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL14 (r24 m) (Seeds.swap_last h0) h26 h35 h47)

theorem t1832 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h69 : W69 m) (h130 : W130 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t1819 ctx m h0 h7 h16 h26 h31 h69 h130)
    (fun h32 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h33 => ctx.cL20 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69))
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => t1831 ctx m h0 h7 h16 h26 h35 h69 h130)

theorem L232 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h69 : W69 m) (h130 : W130 m) : False :=
  t1832 ctx m h0 h7 h16 h26 h69 h130

theorem t1833 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h63 : W63 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h126 : W126 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL242 (r62 m) h42 h26 h7 h16 (Seeds.swap_last h79) (Seeds.swap_first h69))
    (fun h70 => Seeds.five7 (r3960 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h26) (Seeds.swap_first h63) h125)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1834 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h126 : W126 m) (h141 : W141 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1833 ctx m h0 h7 h16 h26 h32 h42 h63 h79 h96 h125 h126)
    (fun h64 => Seeds.six72 (r170 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h7) h79 h42 h141 h64 h26)
    (fun h65 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1835 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h79 : W79 m) (h96 : W96 m) (h125 : W125 m) (h141 : W141 m) : False :=
  branch21 m
    (fun h126 => t1834 ctx m h0 h7 h16 h26 h32 h42 h79 h96 h125 h126 h141)
    (fun h127 => Seeds.unit60 (r2081 m) h127 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => Seeds.unit6 (r2582 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h130 => ctx.cL20 (r26 m) (Seeds.swap_last h0) h32 h130)
    (fun h131 => Seeds.five0 (r3422 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1836 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h79 : W79 m) (h96 : W96 m) (h141 : W141 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit66 (r2599 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last (Seeds.swap_first h141)) h120)
    (fun h121 => Seeds.unit60 (r2087 m) h121 (Seeds.swap_last (Seeds.swap_first h42)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => t1835 ctx m h0 h7 h16 h26 h32 h42 h79 h96 h125 h141)

theorem t1837 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h42 : W42 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit6 (r134 m) h7 (Seeds.swap_last h42) (Seeds.swap_last (Seeds.swap_first h138)))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1836 ctx m h0 h7 h16 h26 h32 h42 h79 h96 h141)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1838 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) (h121 : W121 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit0 (r1832 m) h141 h181)
    (fun h182 => ctx.cL143 (r1092 m) h45 h7 (Seeds.swap_last h121) h96 (Seeds.swap_last (Seeds.swap_first h182)))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => ctx.cL115 (r4160 m) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h185 => Seeds.unit60 (r2121 m) h185 (Seeds.swap_first h26) (Seeds.swap_first h32))

theorem t1839 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) (h141 : W141 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => ctx.cL214 (r3396 m) h161 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h141)) (Seeds.swap_first h96) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h121 => t1838 ctx m h7 h26 h32 h45 h79 h96 h121 h141 h161)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit98 (r1001 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_last h45) h125 (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h96)))

theorem t1840 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) (h161 : W161 m) : False :=
  branch23 m
    (fun h138 => ctx.cL140 (r324 m) (Seeds.swap_last h96) (Seeds.swap_last h32) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h138))
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t1839 ctx m h0 h7 h26 h32 h45 h79 h96 h141 h161)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit60 (r2127 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1841 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h45 : W45 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit52 (r300 m) h96 (Seeds.swap_last h26) (Seeds.swap_first h45) (Seeds.swap_first h156))
    (fun h157 => ctx.cL20 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_first h26) (Seeds.swap_first h32))
    (fun h158 => ctx.cL20 (r3780 m) (Seeds.swap_first h158) (Seeds.swap_first h32) (Seeds.swap_first h26))
    (fun h159 => ctx.cL20 (r3276 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h160 => ctx.cL20 (r3996 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h161 => t1840 ctx m h0 h7 h16 h26 h32 h45 h79 h96 h161)

theorem t1842 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h32 : W32 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch7 m
    (fun h42 => t1837 ctx m h0 h7 h16 h26 h32 h42 h79 h96)
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => t1841 ctx m h0 h7 h16 h26 h32 h45 h79 h96)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit6 (r3372 m) h47 (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h32)))

theorem t1843 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h65 : W65 m) (h66 : W66 m) (h129 : W129 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => ctx.cL143 (r974 m) h33 h26 h120 h66 (Seeds.swap_last (Seeds.swap_first h185)))
    (fun h121 => Seeds.unit111 (r1395 m) (Seeds.swap_last h121) (Seeds.swap_first h129) (Seeds.swap_last h185) h16 (Seeds.swap_first h26) h66)
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t1844 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => ctx.cL8 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.five7 (r4136 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h26))
    (fun h185 => t1843 ctx m h0 h7 h16 h26 h33 h65 h66 h129 h185)

theorem t1845 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => Seeds.six4 (r2600 m) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_first h66))
    (fun h64 => Seeds.six37 (r438 m) (Seeds.swap_first h16) h96 (Seeds.swap_last h66) (Seeds.swap_first h64) (Seeds.swap_last h44) (Seeds.swap_last h79) h33)
    (fun h65 => t1844 ctx m h0 h7 h16 h26 h33 h44 h65 h66 h79 h96 h129 h142)

theorem t1846 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h131 : W131 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => ctx.cL8 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) h66 (Seeds.swap_first h181))
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.six55 (r438 m) h185 (Seeds.swap_last h66) h96 (Seeds.swap_last (Seeds.swap_first h142)) h0 (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last h79) h33 (Seeds.swap_first h16))

theorem t1847 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r1032 m) (Seeds.swap_last h33) h126 h66)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1845 ctx m h0 h7 h16 h26 h33 h44 h66 h79 h96 h129 h142)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => t1846 ctx m h0 h7 h16 h33 h44 h66 h79 h96 h131 h142)

theorem t1848 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.six26 (r3876 m) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h157) (Seeds.swap_first h26) (Seeds.swap_first h0))
    (fun h158 => Seeds.six5 (r846 m) h70 h126 h44 (Seeds.swap_last h158) (Seeds.swap_last h16) (Seeds.swap_first h0))
    (fun h159 => Seeds.six39 (r1982 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h160 => ctx.cL263 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h33) (Seeds.swap_first h160) h7)
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t1849 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h96 : W96 m) (h120 : W120 m) (h129 : W129 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit61 (r2060 m) (Seeds.swap_first h185) (Seeds.swap_last h129) h142 (Seeds.swap_last h157) (Seeds.swap_first h33))
    (fun h158 => Seeds.unit60 (r639 m) h70 (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h158)))
    (fun h159 => Seeds.six39 (r1982 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h160 => ctx.cL263 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h33) (Seeds.swap_first h160) h7)
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t1850 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => t1849 ctx m h0 h7 h16 h26 h33 h44 h70 h96 h120 h129 h142 h185)
    (fun h121 => Seeds.unit107 (r1431 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h96)) h121 (Seeds.swap_last h16) (Seeds.swap_first h26))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.six49 (r3438 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h142)))

theorem t1851 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h63 : W63 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.six7 (r4128 m) (Seeds.swap_last h33) (Seeds.swap_last h63) (Seeds.swap_last h129) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h185 => t1850 ctx m h0 h7 h16 h26 h33 h44 h70 h79 h96 h129 h142 h185)

theorem t1852 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) (h185 : W185 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit61 (r2060 m) (Seeds.swap_first h185) (Seeds.swap_last h129) h142 (Seeds.swap_last h157) (Seeds.swap_first h33))
    (fun h158 => Seeds.six13 (r438 m) (Seeds.swap_first h65) h96 h26 (Seeds.swap_last h44) h33 (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h129) (Seeds.swap_last h7))
    (fun h159 => Seeds.six39 (r1982 m) (Seeds.swap_last (Seeds.swap_first h44)) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h159) (Seeds.swap_last (Seeds.swap_first h16)))
    (fun h160 => ctx.cL263 (r3722 m) (Seeds.swap_first h16) (Seeds.swap_first h44) (Seeds.swap_last h33) (Seeds.swap_first h160) h7)
    (fun h161 => Seeds.unit6 (r564 m) (Seeds.swap_last h44) (Seeds.swap_last h26) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t1853 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h65 : W65 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch30 m
    (fun h180 => ctx.cL20 (r440 m) (Seeds.swap_last h79) h96 h180)
    (fun h181 => Seeds.unit59 (r117 m) (Seeds.swap_last (Seeds.swap_first h181)) (Seeds.swap_last h0) (Seeds.swap_first h70) h26 h16)
    (fun h182 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h183 => Seeds.unit6 (r296 m) h96 h79 h183)
    (fun h184 => Seeds.five7 (r4136 m) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_first h26))
    (fun h185 => t1852 ctx m h0 h7 h16 h26 h33 h44 h65 h96 h129 h142 h185)

theorem t1854 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h129 : W129 m) (h142 : W142 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit0 (r360 m) h26 h62)
    (fun h63 => t1851 ctx m h0 h7 h16 h26 h33 h44 h63 h70 h79 h96 h129 h142)
    (fun h64 => ctx.cL74 (r1758 m) (Seeds.swap_last h129) (Seeds.swap_last h70) (Seeds.swap_last h64) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h96)))
    (fun h65 => t1853 ctx m h0 h7 h16 h26 h33 h44 h65 h70 h79 h96 h129 h142)

theorem t1855 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h70 : W70 m) (h79 : W79 m) (h96 : W96 m) (h142 : W142 m) : False :=
  branch21 m
    (fun h126 => t1848 ctx m h0 h7 h16 h26 h33 h44 h70 h96 h126)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t1854 ctx m h0 h7 h16 h26 h33 h44 h70 h79 h96 h129 h142)
    (fun h130 => Seeds.unit60 (r2823 m) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h44)))
    (fun h131 => Seeds.five13 (r1500 m) (Seeds.swap_last (Seeds.swap_first h7)) h70 h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)

theorem t1856 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h79 : W79 m) (h96 : W96 m) (h142 : W142 m) : False :=
  branch11 m
    (fun h66 => t1847 ctx m h0 h7 h16 h26 h33 h44 h66 h79 h96 h142)
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL16 (r1200 m) h16 (Seeds.swap_last h33) (Seeds.swap_last h69) (Seeds.swap_last h79))
    (fun h70 => t1855 ctx m h0 h7 h16 h26 h33 h44 h70 h79 h96 h142)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t1857 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h44 : W44 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit52 (r3612 m) (Seeds.swap_first h44) (Seeds.swap_first h16) (Seeds.swap_last h138) h7)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cK55 (r438 m) (Seeds.swap_last h79) (Seeds.swap_last h44) (Seeds.swap_last h7) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h141)))
    (fun h142 => t1856 ctx m h0 h7 h16 h26 h33 h44 h79 h96 h142)
    (fun h143 => Seeds.unit72 (r3594 m) (Seeds.swap_first h96) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h33)) h143 (Seeds.swap_last (Seeds.swap_first h26)))

theorem t1858 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h33 : W33 m) (h79 : W79 m) (h96 : W96 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit6 (r968 m) h33 (Seeds.swap_first h42) (Seeds.swap_first h96))
    (fun h43 => Seeds.unit0 (r420 m) (Seeds.swap_last h26) (Seeds.swap_last h43))
    (fun h44 => t1857 ctx m h0 h7 h16 h26 h33 h44 h79 h96)
    (fun h45 => Seeds.five2 (r416 m) h96 h79 (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit61 (r2809 m) (Seeds.swap_last h26) (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h47) (Seeds.swap_last h16))

theorem t1859 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h26 : W26 m) (h35 : W35 m) (h45 : W45 m) (h63 : W63 m) (h66 : W66 m) (h79 : W79 m) (h96 : W96 m) (h127 : W127 m) : False :=
  branch20 m
    (fun h120 => Seeds.six10 (r872 m) (Seeds.swap_last h63) (Seeds.swap_last h16) (Seeds.swap_last h35) h120 (Seeds.swap_first h7) (Seeds.swap_first h96) h127 (Seeds.swap_first h66) (Seeds.swap_first h0))
    (fun h121 => Seeds.unit0 (r1022 m) (Seeds.swap_last h121) (Seeds.swap_last h127))
    (fun h122 => Seeds.unit6 (r360 m) h26 h0 (Seeds.swap_first h122))
    (fun h123 => ctx.cL20 (r366 m) h26 (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit6 (r174 m) (Seeds.swap_last h7) (Seeds.swap_last h26) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit98 (r1001 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h26) (Seeds.swap_last h45) h125 (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h96)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L121 ctx, L232 ctx, t1842 ctx, t1848 ctx, t1858 ctx, t1859 ctx⟩

end SevenDirections.Checked.B22
