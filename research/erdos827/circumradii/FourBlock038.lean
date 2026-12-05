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
import FourLabels43

/-! Conditional deductions for the seven-point chord proof, block 39. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B38

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL3 : ∀ m : Model G, W0 m → W8 m → W46 m → W125 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cL16 : ∀ m : Model G, W0 m → W8 m → W125 m → W130 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL24 : ∀ m : Model G, W0 m → W7 m → W28 m → W34 m → W138 m → False
  cL152 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W129 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL140 : ∀ m : Model G, W0 m → W7 m → W43 m → W123 m → W185 m → False
  cL22 : ∀ m : Model G, W0 m → W7 m → W14 m → W25 m → W70 m → W81 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL298 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W82 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL41 : ∀ m : Model G, W0 m → W7 m → W15 m → W28 m → W35 m → W123 m → False
  cL270 : ∀ m : Model G, W0 m → W7 m → W15 m → W29 m → W124 m → W160 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL258 : ∀ m : Model G, W0 m → W7 m → W26 m → W47 m → W82 m → W125 m → False
  cL142 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W100 m → W156 m → False
  cL82 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W127 m → W185 m → False
  cL291 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → W160 m → False
  cL216 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W127 m → W157 m → False
  cL266 : ∀ m : Model G, W0 m → W7 m → W26 m → W82 m → W125 m → W126 m → False
  cL86 : ∀ m : Model G, W0 m → W7 m → W26 m → W100 m → W126 m → W156 m → False
  cL65 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W70 m → W126 m → False
  cL114 : ∀ m : Model G, W0 m → W7 m → W28 m → W32 m → W47 m → W71 m → False
  cL246 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W44 m → W65 m → False
  cL209 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W67 m → False
  cL56 : ∀ m : Model G, W0 m → W7 m → W28 m → W79 m → W128 m → W180 m → False
  cL52 : ∀ m : Model G, W0 m → W7 m → W28 m → W83 m → W125 m → W180 m → False
  ct3032 : ∀ m : Model G, W7 m → W14 m → W46 m → W61 m → W79 m → W98 m → W124 m → W138 m → W160 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL30 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W79 m → W124 m → False
  cL162 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W80 m → W138 m → False
  cL190 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W143 m → False
  cL98 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W129 m → W138 m → False
  cL211 : ∀ m : Model G, W0 m → W7 m → W29 m → W47 m → W82 m → W124 m → False
  cL32 : ∀ m : Model G, W0 m → W7 m → W29 m → W68 m → W139 m → W182 m → False

theorem t3033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => ctx.cL24 (r3732 m) (Seeds.swap_first h46) (Seeds.swap_first h14) (Seeds.swap_last h138) (Seeds.swap_last h156) (Seeds.swap_first h0))
    (fun h157 => ctx.cL286 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_first h46) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.ct3032 m h7 h14 h46 h61 h79 h98 h124 h138 h160)
    (fun h161 => ctx.cL24 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h161) (Seeds.swap_first h79))

theorem t3034 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t3033 ctx m h0 h7 h14 h29 h46 h61 h79 h98 h124 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t3035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3034 ctx m h0 h7 h14 h29 h46 h61 h79 h98 h124)
    (fun h15 => ctx.cL65 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) h46 (Seeds.swap_first h29) h124)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL103 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 h98 (Seeds.swap_last h0) h79 h17)

theorem t3036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h138 : W138 m) (h180 : W180 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL165 (r3374 m) h101 (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_first h180) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h0))
    (fun h15 => ctx.cL65 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) h46 (Seeds.swap_first h29) h124)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => Seeds.six26 (r3750 m) (Seeds.swap_last h138) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last h180) (Seeds.swap_first h61) (Seeds.swap_first h7))

theorem t3037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => t3036 ctx m h0 h7 h29 h46 h61 h79 h101 h124 h138 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => ctx.cL66 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h183) (Seeds.swap_first h124))
    (fun h184 => ctx.cL20 (r398 m) h79 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3038 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h31 : W31 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r239 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h7) (Seeds.swap_first h46) h61 h17)
    (fun h157 => ctx.cL286 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_last h61) (Seeds.swap_first h46) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h157)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.six74 (r2288 m) h143 (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_first h31) h160 h7 (Seeds.swap_first h180))
    (fun h161 => ctx.cL24 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h161) (Seeds.swap_first h79))

theorem t3039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h143 : W143 m) (h180 : W180 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t3038 ctx m h7 h17 h29 h31 h46 h61 h79 h124 h143 h180)
    (fun h32 => ctx.cL86 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_first h101) (Seeds.swap_last (Seeds.swap_first h180)) (Seeds.swap_last h0) (Seeds.swap_last h61))
    (fun h33 => ctx.cL197 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h101) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h33) (Seeds.swap_last h7))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => t3039 ctx m h0 h7 h17 h29 h46 h61 h79 h101 h124 h143 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.six4 (r1706 m) (Seeds.swap_last h124) (Seeds.swap_first h7) h79 (Seeds.swap_last (Seeds.swap_first h101)) h182 (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h143)))
    (fun h183 => ctx.cL66 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h183) (Seeds.swap_first h124))
    (fun h184 => ctx.cL20 (r398 m) h79 (Seeds.swap_last h61) (Seeds.swap_last (Seeds.swap_first h184)))
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t3041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => ctx.cL20 (r128 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))
    (fun h15 => ctx.cL65 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) h46 (Seeds.swap_first h29) h124)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t3040 ctx m h0 h7 h17 h29 h46 h61 h79 h101 h124 h143)

theorem t3042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t3037 ctx m h0 h7 h29 h46 h61 h79 h101 h124 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => t3041 ctx m h0 h7 h29 h46 h61 h79 h101 h124 h143)

theorem t3043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t3035 ctx m h0 h7 h29 h46 h61 h79 h98 h124)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h101 => t3042 ctx m h0 h7 h29 h46 h61 h79 h101 h124)

theorem t3044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => Seeds.unit0 (r962 m) h33 h127)
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => ctx.cL165 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h124) (Seeds.swap_last h129))
    (fun h130 => Seeds.six26 (r2580 m) (Seeds.swap_last (Seeds.swap_first h124)) h29 (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h130) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h131 => ctx.cL20 (r2 m) h0 h14 h131)

theorem t3045 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL103 (r3602 m) (Seeds.swap_first h14) (Seeds.swap_first h46) (Seeds.swap_last h31) (Seeds.swap_last h79) h0 h63)
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3044 ctx m h0 h7 h14 h29 h33 h46 h63 h79 h124 h138)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3046 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r872 m) h126 h138)
    (fun h127 => ctx.cL103 (r170 m) (Seeds.swap_last h7) h79 h63 h17 h124 h127)
    (fun h128 => ctx.cL66 m h0 h7 h29 h128 h138)
    (fun h129 => ctx.cL165 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h124) (Seeds.swap_last h129))
    (fun h130 => Seeds.unit0 (r1926 m) h17 (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2702 m) (Seeds.swap_last h131) (Seeds.swap_last h160))

theorem t3047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit60 (r647 m) h63 (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h156)))
    (fun h157 => ctx.cL298 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h124) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3046 ctx m h0 h7 h17 h29 h46 h63 h79 h124 h138 h160)
    (fun h161 => Seeds.unit60 (r631 m) h17 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3045 ctx m h0 h7 h14 h29 h46 h63 h79 h124 h138)
    (fun h15 => ctx.cL65 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) h46 (Seeds.swap_first h29) h124)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t3047 ctx m h0 h7 h17 h29 h46 h63 h79 h124 h138)

theorem t3049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h96 : W96 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r248 m) h31 h96)
    (fun h32 => Seeds.unit66 (r1023 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_first h32))
    (fun h33 => ctx.cL266 (r2220 m) (Seeds.swap_first h96) h29 (Seeds.swap_first h33) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h46) (Seeds.swap_last h79))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => t3049 ctx m h0 h7 h17 h29 h46 h63 h79 h96 h124)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => Seeds.unit60 (r1328 m) h7 h98 h182)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h101 => Seeds.six4 (r1706 m) (Seeds.swap_last h124) (Seeds.swap_first h7) h79 (Seeds.swap_last (Seeds.swap_first h101)) h182 (Seeds.swap_last h17) (Seeds.swap_last (Seeds.swap_first h143)))

theorem t3051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) (h184 : W184 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit61 (r603 m) h63 h79 (Seeds.swap_last h66) (Seeds.swap_first h184) h143)
    (fun h67 => ctx.cL142 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h79)) (Seeds.swap_last h67) (Seeds.swap_first h0))
    (fun h68 => ctx.cL140 (r3840 m) (Seeds.swap_first h17) (Seeds.swap_first h68) (Seeds.swap_first h184) h0 h29)
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit66 (r369 m) h71 h143 (Seeds.swap_first h124) (Seeds.swap_first h63))

theorem t3052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1694 m) h63 (Seeds.swap_last h180))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t3050 ctx m h0 h7 h17 h29 h46 h63 h79 h124 h143 h182)
    (fun h183 => ctx.cL66 (r396 m) h79 (Seeds.swap_last h7) (Seeds.swap_first h46) (Seeds.swap_first h183) (Seeds.swap_first h124))
    (fun h184 => t3051 ctx m h0 h17 h29 h46 h63 h79 h124 h143 h184)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.five17 (r2454 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h143) (Seeds.swap_last h14))
    (fun h15 => ctx.cL65 (r170 m) (Seeds.swap_last h7) h79 (Seeds.swap_first h15) h46 (Seeds.swap_first h29) h124)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t3052 ctx m h0 h7 h17 h29 h46 h63 h79 h124 h143)

theorem t3054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => t3048 ctx m h0 h7 h29 h46 h63 h79 h124 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1202 m) h46 h140)
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r3792 m) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_first h142) h7)
    (fun h143 => t3053 ctx m h0 h7 h29 h46 h63 h79 h124 h143)

theorem t3055 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h79 : W79 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3043 ctx m h0 h7 h29 h46 h61 h79 h124)
    (fun h62 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h63 => t3054 ctx m h0 h7 h29 h46 h63 h79 h124)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L30 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h79 : W79 m) (h124 : W124 m) : False :=
  t3055 ctx m h0 h7 h29 h46 h79 h124

theorem t3056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r492 m) h14 (Seeds.swap_last h80))
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => ctx.cL291 (r1644 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last h17) (Seeds.swap_first h7) (Seeds.swap_first h80) (Seeds.swap_last h46) (Seeds.swap_last (Seeds.swap_first h29)))

theorem L162 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h80 : W80 m) (h138 : W138 m) : False :=
  t3056 ctx m h0 h7 h29 h46 h80 h138

theorem t3057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => ctx.cL242 (r272 m) h61 h66 (Seeds.swap_last h0) h29 (Seeds.swap_last h7) (Seeds.swap_first h46))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL209 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 h69 (Seeds.swap_last h143) h124)
    (fun h70 => Seeds.five37 (r432 m) (Seeds.swap_last h80) (Seeds.swap_last h61) h15 (Seeds.swap_first h70) h156)
    (fun h71 => Seeds.unit6 (r2654 m) h71 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h80)))

theorem t3058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t3057 ctx m h0 h7 h15 h29 h46 h61 h80 h124 h143 h156)
    (fun h157 => ctx.cL258 (r3086 m) (Seeds.swap_last (Seeds.swap_first h157)) h143 (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h129))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL270 m h0 h7 h15 h29 h124 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit66 (r3075 m) (Seeds.swap_last h61) (Seeds.swap_last h127) (Seeds.swap_last h15) (Seeds.swap_last h7))
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3058 ctx m h0 h7 h15 h29 h46 h61 h80 h124 h129 h143)
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t3060 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) (h182 : W182 m) : False :=
  branch11 m
    (fun h66 => Seeds.six60 (r4094 m) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last h66) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h129)))
    (fun h67 => Seeds.six5 (r1812 m) (Seeds.swap_first h29) h124 h67 (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => ctx.cL209 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h80 h69 (Seeds.swap_last h143) h124)
    (fun h70 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h71 => Seeds.unit66 (r369 m) h71 h143 (Seeds.swap_first h124) (Seeds.swap_first h63))

theorem t3061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch30 m
    (fun h180 => ctx.cL114 (r1856 m) (Seeds.swap_last h124) h180 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h80) (Seeds.swap_first h0))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t3060 ctx m h7 h15 h29 h46 h63 h80 h124 h129 h143 h182)
    (fun h183 => Seeds.six80 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h32) (Seeds.swap_last h46) (Seeds.swap_last h63) (Seeds.swap_first h15) (Seeds.swap_first h183))
    (fun h184 => ctx.cL6 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80 (Seeds.swap_first h15))
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h129 : W129 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => t3061 ctx m h0 h7 h15 h29 h32 h46 h63 h80 h124 h129 h143)
    (fun h33 => Seeds.unit60 (r3547 m) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h15)) (Seeds.swap_last (Seeds.swap_first h33)))
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit0 (r842 m) h15 h126)
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => t3062 ctx m h0 h7 h15 h29 h46 h63 h80 h124 h129 h143)
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t3064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t3063 ctx m h0 h7 h15 h29 h46 h63 h80 h124 h143 h156)
    (fun h157 => ctx.cL298 (r3060 m) (Seeds.swap_first h157) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h124) (Seeds.swap_last h46) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL270 m h0 h7 h15 h29 h124 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h29 : W29 m) (h46 : W46 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3059 ctx m h0 h7 h15 h29 h46 h61 h80 h124 h143)
    (fun h62 => ctx.cK54 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h124)
    (fun h63 => t3064 ctx m h0 h7 h15 h29 h46 h63 h80 h124 h143)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3066 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h61 : W61 m) (h80 : W80 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit59 (r239 m) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h7) (Seeds.swap_first h46) h61 h17)
    (fun h157 => Seeds.unit82 (r4708 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h46 h7 h80 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit60 (r1377 m) h160 (Seeds.swap_first h61) (Seeds.swap_first h80))
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h66 : W66 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3495 m) (Seeds.swap_last h80) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h128)))
    (fun h129 => ctx.cL82 (r1920 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h129) h0 (Seeds.swap_first h46) h29)
    (fun h130 => Seeds.unit6 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r654 m) h29 (Seeds.swap_last h131) (Seeds.swap_last h143))

theorem t3068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h66 : W66 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => t3067 ctx m h0 h17 h29 h46 h66 h80 h124 h143 h156)
    (fun h157 => Seeds.unit82 (r4708 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h46 h7 h80 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.five32 (r1920 m) (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_first h80) h124 (Seeds.swap_first h160) h29)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h33 : W33 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => ctx.cL114 (r1856 m) (Seeds.swap_last h124) h180 (Seeds.swap_last h143) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h80) (Seeds.swap_first h0))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.five2 (r4080 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last h67))
    (fun h184 => ctx.cL20 (r2450 m) (Seeds.swap_last (Seeds.swap_first h63)) h184 h80)
    (fun h185 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t3070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r968 m) h33 h156)
    (fun h157 => Seeds.unit82 (r4708 m) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h143) h46 h7 h80 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3069 ctx m h0 h7 h33 h63 h67 h80 h124 h143 h160)
    (fun h161 => Seeds.unit0 (r3422 m) (Seeds.swap_last h143) (Seeds.swap_last h161))

theorem t3071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h67 : W67 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit0 (r242 m) h31 h67)
    (fun h32 => Seeds.unit100 (r465 m) h63 (Seeds.swap_last h143) h67 (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h33 => t3070 ctx m h0 h7 h17 h29 h33 h46 h63 h67 h80 h124 h143)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h63 : W63 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => t3068 ctx m h0 h7 h17 h29 h46 h66 h80 h124 h143)
    (fun h67 => t3071 ctx m h0 h7 h17 h29 h46 h63 h67 h80 h124 h143)
    (fun h68 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h69 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.unit66 (r369 m) h71 h143 (Seeds.swap_first h124) (Seeds.swap_first h63))

theorem t3073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3066 ctx m h7 h17 h29 h46 h61 h80 h143)
    (fun h62 => ctx.cK54 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h124)
    (fun h63 => t3072 ctx m h0 h7 h17 h29 h46 h63 h80 h124 h143)
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h80 : W80 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.five2 (r1806 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h124) (Seeds.swap_last h143) (Seeds.swap_last h14))
    (fun h15 => t3065 ctx m h0 h7 h15 h29 h46 h80 h124 h143)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t3073 ctx m h0 h7 h17 h29 h46 h80 h124 h143)

theorem t3075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h124 : W124 m) (h143 : W143 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => L30 ctx m h0 h7 h29 h46 h79 h124)
    (fun h80 => t3074 ctx m h0 h7 h29 h46 h80 h124 h143)
    (fun h81 => Seeds.five13 (r756 m) (Seeds.swap_last (Seeds.swap_first h0)) h46 h7 (Seeds.swap_first h143) h81)
    (fun h82 => ctx.cL20 (r1490 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h83 => Seeds.unit0 (r3360 m) h83 h143)

theorem L190 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h124 : W124 m) (h143 : W143 m) : False :=
  t3075 ctx m h0 h7 h29 h46 h124 h143

theorem t3076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h64 => ctx.cL65 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h46 (Seeds.swap_first h138))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => Seeds.six8 (r180 m) (Seeds.swap_last (Seeds.swap_first h160)) h0 (Seeds.swap_first h138) (Seeds.swap_first h183) h124 (Seeds.swap_last h14))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL52 (r1832 m) h124 (Seeds.swap_first h138) h185 (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_last h160) (Seeds.swap_last h33))

theorem t3078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t3076 ctx m h0 h7 h14 h29 h33 h46 h121 h129 h138)
    (fun h122 => ctx.cL246 (r902 m) h138 h122 h129 (Seeds.swap_first h14) (Seeds.swap_first h0) (Seeds.swap_first h160))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t3077 ctx m h0 h7 h14 h29 h33 h124 h129 h138 h160)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h61 : W61 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => ctx.cL20 (r270 m) h61 (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL14 (r2352 m) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h129) (Seeds.swap_last (Seeds.swap_first h161)) (Seeds.swap_last h124))
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3080 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) (h161 : W161 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3079 ctx m h0 h7 h29 h33 h61 h129 h138 h161)
    (fun h62 => ctx.cL22 (r126 m) h7 h0 (Seeds.swap_last h14) h62 h46 h33)
    (fun h63 => Seeds.unit59 (r223 m) (Seeds.swap_last (Seeds.swap_first h161)) h7 h29 (Seeds.swap_last h14) h63)
    (fun h64 => ctx.cL65 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h46 (Seeds.swap_first h138))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3081 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => ctx.cL286 m h0 h7 h14 h29 h138 h157)
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3078 ctx m h0 h7 h14 h29 h33 h46 h129 h138 h160)
    (fun h161 => t3080 ctx m h0 h7 h14 h29 h33 h46 h129 h138 h161)

theorem t3082 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h29 : W29 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => Seeds.unit0 (r510 m) (Seeds.swap_last h14) (Seeds.swap_last h32))
    (fun h33 => t3081 ctx m h0 h7 h14 h29 h33 h46 h129 h138)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h97 : W97 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.five7 (r2006 m) (Seeds.swap_last h181) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h46)) (Seeds.swap_last (Seeds.swap_first h32)))
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => ctx.cL277 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h183)) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.five21 (r4160 m) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h7)))

theorem t3084 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => ctx.cL276 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h17)) (Seeds.swap_first h160) (Seeds.swap_last h96) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h97 => t3083 ctx m h0 h7 h17 h29 h32 h46 h97 h129 h138 h160)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => ctx.cL20 (r2522 m) h29 (Seeds.swap_last h100) (Seeds.swap_last h46))
    (fun h101 => ctx.cL266 (r3608 m) (Seeds.swap_first h32) (Seeds.swap_first h46) (Seeds.swap_first h101) (Seeds.swap_last h138) h29 (Seeds.swap_last h0))

theorem t3085 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h32 : W32 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => ctx.cL298 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) h138 (Seeds.swap_last (Seeds.swap_first h29)) h7 (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3084 ctx m h0 h7 h17 h29 h32 h46 h129 h138 h160)
    (fun h161 => ctx.cL20 (r3266 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last h161) (Seeds.swap_last h32))

theorem t3086 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h121 : W121 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL20 (r990 m) h121 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.six4 (r1994 m) (Seeds.swap_last (Seeds.swap_first h138)) (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h129) (Seeds.swap_last h63) (Seeds.swap_first h121))
    (fun h64 => ctx.cL65 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h46 (Seeds.swap_first h138))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3087 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h67 : W67 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cK54 (r168 m) (Seeds.swap_last h7) h62 h0 (Seeds.swap_first h29) h124)
    (fun h63 => Seeds.six66 (r2580 m) h29 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last h0) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h64 => ctx.cL65 (r126 m) h7 h0 h64 (Seeds.swap_first h29) h46 (Seeds.swap_first h138))
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3088 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch11 m
    (fun h66 => ctx.cL82 (r1920 m) h17 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last h129) h0 (Seeds.swap_first h46) h29)
    (fun h67 => t3087 ctx m h0 h7 h29 h33 h46 h67 h124 h129 h138)
    (fun h68 => ctx.cL152 m h0 h7 h29 h68 h129)
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1950 m) (Seeds.swap_last h17) (Seeds.swap_last h70))
    (fun h71 => Seeds.six5 (r2334 m) (Seeds.swap_last h46) (Seeds.swap_first h33) (Seeds.swap_last h185) (Seeds.swap_last h71) h160 (Seeds.swap_last h29))

theorem t3089 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1712 m) h129 h180)
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => ctx.cL165 m h0 h7 h29 h138 h182)
    (fun h183 => Seeds.five32 (r1728 m) (Seeds.swap_last h124) h183 h17 (Seeds.swap_first h33) (Seeds.swap_last h46))
    (fun h184 => ctx.cL216 (r1622 m) (Seeds.swap_first h138) h124 h129 (Seeds.swap_first h184) (Seeds.swap_last h46) (Seeds.swap_last h33))
    (fun h185 => t3088 ctx m h0 h7 h17 h29 h33 h46 h124 h129 h138 h160 h185)

theorem t3090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit6 (r1712 m) h129 (Seeds.swap_first h138) (Seeds.swap_first h156))
    (fun h157 => ctx.cL298 (r1164 m) (Seeds.swap_last h157) (Seeds.swap_last h46) h138 (Seeds.swap_last (Seeds.swap_first h29)) h7 (Seeds.swap_last (Seeds.swap_first h17)))
    (fun h158 => Seeds.unit0 (r1208 m) h46 h158)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => t3089 ctx m h0 h7 h17 h29 h33 h46 h124 h129 h138 h160)
    (fun h161 => ctx.cL20 (r1718 m) h129 (Seeds.swap_last h124) (Seeds.swap_last (Seeds.swap_first h161)))

theorem t3091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h33 : W33 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r878 m) h120 (Seeds.swap_last h138))
    (fun h121 => t3086 ctx m h0 h7 h29 h33 h46 h121 h129 h138)
    (fun h122 => ctx.cL209 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h129) (Seeds.swap_last h122) (Seeds.swap_last (Seeds.swap_first h17)) h46)
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => t3090 ctx m h0 h7 h17 h29 h33 h46 h124 h129 h138)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h17 : W17 m) (h29 : W29 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit60 (r3498 m) (Seeds.swap_last h7) (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h32 => t3085 ctx m h0 h7 h17 h29 h32 h46 h129 h138)
    (fun h33 => t3091 ctx m h0 h7 h17 h29 h33 h46 h129 h138)
    (fun h34 => Seeds.unit0 (r1260 m) (Seeds.swap_last h34) (Seeds.swap_last h46))
    (fun h35 => ctx.cL16 (r3734 m) (Seeds.swap_first h46) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h29)) h7)

theorem t3093 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => t3082 ctx m h0 h7 h14 h29 h46 h129 h138)
    (fun h15 => Seeds.unit0 (r848 m) h15 h138)
    (fun h16 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h17 => t3092 ctx m h0 h7 h17 h29 h46 h129 h138)

theorem L98 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h46 : W46 m) (h129 : W129 m) (h138 : W138 m) : False :=
  t3093 ctx m h0 h7 h29 h46 h129 h138

theorem t3094 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h35 : W35 m) (h47 : W47 m) (h68 : W68 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r848 m) h15 h138)
    (fun h139 => ctx.cL56 (r3384 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_first h0))
    (fun h140 => Seeds.unit60 (r3519 m) (Seeds.swap_last h140) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => ctx.cL20 (r4104 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t3095 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h35 : W35 m) (h47 : W47 m) (h68 : W68 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch2 m
    (fun h12 => Seeds.unit0 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h12))
    (fun h13 => Seeds.unit0 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h13))
    (fun h14 => Seeds.unit0 (r486 m) h14 (Seeds.swap_last h68))
    (fun h15 => t3094 ctx m h0 h7 h15 h35 h47 h68 h82 h124)
    (fun h16 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h17 => ctx.cL20 (r1448 m) (Seeds.swap_first h7) h17 h47)

theorem t3096 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h61 : W61 m) (h69 : W69 m) (h97 : W97 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => ctx.cL41 (r3984 m) (Seeds.swap_last (Seeds.swap_first h35)) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h129 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h130 => Seeds.unit60 (r685 m) h47 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t3097 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit60 (r1365 m) h124 (Seeds.swap_last (Seeds.swap_first h66)) (Seeds.swap_last (Seeds.swap_first h97)))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => t3095 ctx m h0 h7 h35 h47 h68 h82 h124)
    (fun h69 => t3096 ctx m h0 h29 h35 h47 h61 h69 h97 h124 h156)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t3098 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => t3097 ctx m h0 h7 h29 h35 h47 h61 h82 h97 h124 h156)
    (fun h157 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h158 => Seeds.five21 (r3924 m) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last (Seeds.swap_first h158)) (Seeds.swap_last h124) h0)
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_first h47))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t3099 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h129 : W129 m) : False :=
  branch11 m
    (fun h66 => Seeds.six11 (r3684 m) (Seeds.swap_last h61) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last (Seeds.swap_first h98)) (Seeds.swap_first h82) (Seeds.swap_last h66))
    (fun h67 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h68 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h69 => Seeds.unit0 (r1682 m) h69 h129)
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => Seeds.unit60 (r2095 m) (Seeds.swap_last h71) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t3100 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) (h156 : W156 m) : False :=
  branch21 m
    (fun h126 => Seeds.unit61 (r708 m) h29 (Seeds.swap_last h0) h61 (Seeds.swap_last h124) (Seeds.swap_last h126))
    (fun h127 => Seeds.unit0 (r992 m) h127 h156)
    (fun h128 => Seeds.unit60 (r3489 m) (Seeds.swap_last h98) h0 (Seeds.swap_first h128))
    (fun h129 => t3099 ctx m h7 h29 h47 h61 h82 h98 h129)
    (fun h130 => Seeds.unit60 (r685 m) h47 (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => Seeds.unit60 (r2089 m) (Seeds.swap_last h131) h29 (Seeds.swap_first h47))

theorem t3101 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch26 m
    (fun h156 => t3100 ctx m h0 h7 h29 h47 h61 h82 h98 h124 h156)
    (fun h157 => Seeds.five34 (r966 m) (Seeds.swap_last (Seeds.swap_first h0)) h157 h7 (Seeds.swap_last h47) h82)
    (fun h158 => Seeds.unit60 (r2054 m) h0 (Seeds.swap_last h98) (Seeds.swap_last h158))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => Seeds.unit6 (r2712 m) (Seeds.swap_last h160) h29 (Seeds.swap_first h47))
    (fun h161 => Seeds.unit0 (r3372 m) h47 (Seeds.swap_last h161))

theorem t3102 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h35 : W35 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h97 => t3098 ctx m h0 h7 h29 h35 h47 h61 h82 h97 h124)
    (fun h98 => t3101 ctx m h0 h7 h29 h47 h61 h82 h98 h124)
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit6 (r2718 m) (Seeds.swap_last h100) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h101 => Seeds.unit0 (r3396 m) (Seeds.swap_last h47) (Seeds.swap_last h101))

theorem t3103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h61 : W61 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => ctx.cL20 (r2174 m) (Seeds.swap_first h31) h29 (Seeds.swap_first h47))
    (fun h32 => ctx.cL14 (r26 m) (Seeds.swap_last h0) h32 h29 (Seeds.swap_first h47))
    (fun h33 => ctx.cL20 (r2294 m) (Seeds.swap_first h33) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h47)))
    (fun h34 => ctx.cL20 (r3728 m) (Seeds.swap_first h34) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h29))
    (fun h35 => t3102 ctx m h0 h7 h29 h35 h47 h61 h82 h124)

theorem t3104 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t3103 ctx m h0 h7 h29 h47 h61 h82 h124)
    (fun h62 => ctx.cL3 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_last h82) (Seeds.swap_first h0))
    (fun h63 => Seeds.five0 (r2676 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem L211 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h47 : W47 m) (h82 : W82 m) (h124 : W124 m) : False :=
  t3104 ctx m h0 h7 h29 h47 h82 h124

theorem t3105 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h42 : W42 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch16 m
    (fun h96 => Seeds.six79 (r2220 m) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_last (Seeds.swap_first h139)) h83 h29 (Seeds.swap_last h161) (Seeds.swap_first h182) (Seeds.swap_last h7))
    (fun h97 => Seeds.six19 (r722 m) h182 h97 h33 h121 h7 (Seeds.swap_first h161))
    (fun h98 => Seeds.unit0 (r518 m) h68 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2556 m) (Seeds.swap_last h29) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit59 (r104 m) h182 h42 h100 h7 h33)
    (fun h101 => Seeds.unit66 (r9 m) h101 h128 h121 (Seeds.swap_first h29))

theorem t3106 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h64 : W64 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => t3105 ctx m h7 h29 h33 h42 h68 h83 h121 h128 h139 h161 h182)
    (fun h43 => Seeds.six5 (r3840 m) h64 (Seeds.swap_first h182) (Seeds.swap_last h43) (Seeds.swap_first h161) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h68))
    (fun h44 => Seeds.unit60 (r2817 m) h182 (Seeds.swap_first h7) (Seeds.swap_first h44))
    (fun h45 => Seeds.unit0 (r1082 m) h45 h139)
    (fun h46 => Seeds.six7 (r912 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h161) h139 h46 h128 (Seeds.swap_last h33))
    (fun h47 => Seeds.unit0 (r3390 m) (Seeds.swap_last h47) (Seeds.swap_last h83))

theorem t3107 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h161 : W161 m) (h182 : W182 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h62 => ctx.cL28 (r168 m) (Seeds.swap_last h7) h62 h0 h68 (Seeds.swap_first h29))
    (fun h63 => ctx.cL258 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_last (Seeds.swap_first h63)) h182 (Seeds.swap_last h128) (Seeds.swap_last h7))
    (fun h64 => t3106 ctx m h7 h29 h33 h64 h68 h83 h121 h128 h139 h161 h182)
    (fun h65 => Seeds.unit0 (r2550 m) (Seeds.swap_last h29) (Seeds.swap_last h65))

theorem t3108 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h33 : W33 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch26 m
    (fun h156 => Seeds.unit0 (r998 m) h121 (Seeds.swap_last h156))
    (fun h157 => Seeds.unit0 (r1112 m) h139 h157)
    (fun h158 => Seeds.unit60 (r3513 m) (Seeds.swap_last h158) (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h159 => Seeds.unit0 (r2532 m) h29 (Seeds.swap_last h159))
    (fun h160 => ctx.cL82 (r3998 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h128)) (Seeds.swap_first h182) (Seeds.swap_last h139) (Seeds.swap_last h29) (Seeds.swap_first h7))
    (fun h161 => t3107 ctx m h0 h7 h29 h33 h68 h83 h121 h128 h139 h161 h182)

theorem t3109 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h83 : W83 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => Seeds.unit66 (r1233 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_first h68) (Seeds.swap_first h31))
    (fun h32 => Seeds.unit0 (r480 m) h32 h68)
    (fun h33 => t3108 ctx m h0 h7 h29 h33 h68 h83 h121 h128 h139 h182)
    (fun h34 => Seeds.unit6 (r1200 m) h34 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h35 => Seeds.unit60 (r2119 m) (Seeds.swap_last h83) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h35)))

theorem t3110 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h121 : W121 m) (h128 : W128 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h80 => Seeds.unit0 (r542 m) (Seeds.swap_last h68) (Seeds.swap_last h80))
    (fun h81 => Seeds.five34 (r2912 m) (Seeds.swap_first h81) (Seeds.swap_first h29) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h128))
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => t3109 ctx m h0 h7 h29 h68 h83 h121 h128 h139 h182)

theorem t3111 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h128 : W128 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch20 m
    (fun h120 => Seeds.five0 (r1280 m) (Seeds.swap_last h120) (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h182)) (Seeds.swap_first h68))
    (fun h121 => t3110 ctx m h0 h7 h29 h68 h121 h128 h139 h182)
    (fun h122 => Seeds.unit0 (r1142 m) (Seeds.swap_last h122) (Seeds.swap_last h139))
    (fun h123 => ctx.cL20 (r2544 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h7))
    (fun h124 => ctx.cL197 (r3152 m) (Seeds.swap_first h124) (Seeds.swap_first h139) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) (Seeds.swap_last (Seeds.swap_first h29)) h128)
    (fun h125 => Seeds.unit0 (r2526 m) h29 (Seeds.swap_last h125))

theorem t3112 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h139 : W139 m) (h182 : W182 m) : False :=
  branch21 m
    (fun h126 => ctx.cL20 (r876 m) h126 (Seeds.swap_first h0) (Seeds.swap_first h68))
    (fun h127 => ctx.cL3 (r996 m) h127 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h128 => t3111 ctx m h0 h7 h29 h68 h128 h139 h182)
    (fun h129 => ctx.cL152 m h0 h7 h29 h68 h129)
    (fun h130 => ctx.cL20 (r3894 m) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_first h68) (Seeds.swap_first h0))
    (fun h131 => ctx.cL20 (r4014 m) (Seeds.swap_last (Seeds.swap_first h131)) (Seeds.swap_last (Seeds.swap_first h68)) (Seeds.swap_last (Seeds.swap_first h0)))

theorem L32 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h29 : W29 m) (h68 : W68 m) (h139 : W139 m) (h182 : W182 m) : False :=
  t3112 ctx m h0 h7 h29 h68 h139 h182

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L30 ctx, L162 ctx, L190 ctx, L98 ctx, L211 ctx, L32 ctx⟩

end SevenDirections.Checked.B38
