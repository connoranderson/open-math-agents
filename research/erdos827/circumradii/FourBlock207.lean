import FourChoiceCore
import FourLabels03
import FourLabels04
import FourLabels08
import FourLabels09
import FourLabels10
import FourLabels11
import FourLabels12
import FourLabels15
import FourLabels17
import FourLabels18
import FourLabels19
import FourLabels22
import FourLabels23
import FourLabels24
import FourLabels25
import FourLabels26
import FourLabels29
import FourLabels30
import FourLabels31
import FourLabels32
import FourLabels33

/-! Conditional deductions for the seven-point chord proof, block 208. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B207

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cK63 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W122 m → False
  cK49 : ∀ m : Model G, W0 m → W7 m → W25 m → W62 m → W120 m → False
  cK54 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W120 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cK77 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W123 m → False
  cK69 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cK74 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W124 m → False
  cK59 : ∀ m : Model G, W0 m → W7 m → W26 m → W61 m → W120 m → False
  cK61 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W120 m → False
  cK76 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → False
  cK75 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W120 m → False
  cK65 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W125 m → False
  cK50 : ∀ m : Model G, W0 m → W7 m → W25 m → W62 m → W122 m → False
  cK73 : ∀ m : Model G, W0 m → W7 m → W27 m → W64 m → W125 m → False
  cK67 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W121 m → False
  cK62 : ∀ m : Model G, W0 m → W7 m → W26 m → W63 m → W121 m → False
  cK66 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W120 m → False
  cK57 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W123 m → False
  cK71 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W121 m → False
  cK78 : ∀ m : Model G, W0 m → W8 m → W29 m → W63 m → W120 m → False
  cK70 : ∀ m : Model G, W0 m → W7 m → W26 m → W65 m → W120 m → False
  ct15905 : ∀ m : Model G, W4 m → W6 m → False
  ct15931 : ∀ m : Model G, W4 m → W7 m → False
  ct15936 : ∀ m : Model G, W4 m → W8 m → W24 m → False
  ct15941 : ∀ m : Model G, W4 m → W8 m → W25 m → False
  ct15942 : ∀ m : Model G, W4 m → W8 m → W28 m → W60 m → False
  ct15943 : ∀ m : Model G, W4 m → W8 m → W28 m → W61 m → False
  ct15944 : ∀ m : Model G, W4 m → W8 m → W28 m → W63 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct16022 : ∀ m : Model G, W4 m → False
  ct16023 : ∀ m : Model G, W5 m → W6 m → W25 m → W60 m → False
  ct16024 : ∀ m : Model G, W5 m → W6 m → W25 m → W62 m → False
  ct16025 : ∀ m : Model G, W5 m → W6 m → W25 m → W64 m → False

theorem t15945 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h28 : W28 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit51 (r2880 m) (Seeds.swap_first h28) (Seeds.swap_first h64) (Seeds.swap_last h120))
    (fun h121 => Seeds.unit37 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit16 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit53 (r2904 m) (Seeds.swap_first h64) (Seeds.swap_first h28) (Seeds.swap_last h123) h4)
    (fun h124 => Seeds.unit20 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => ctx.cK49 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15946 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h28 : W28 m) : False :=
  branch10 m
    (fun h60 => ctx.ct15942 m h4 h8 h28 h60)
    (fun h61 => ctx.ct15943 m h4 h8 h28 h61)
    (fun h62 => Seeds.unit27 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h62))
    (fun h63 => ctx.ct15944 m h4 h8 h28 h63)
    (fun h64 => t15945 ctx m h4 h8 h28 h64)
    (fun h65 => Seeds.unit55 (r2880 m) (Seeds.swap_first h28) (Seeds.swap_first h65) h4)

theorem t15947 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h29 : W29 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => ctx.cK77 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_last h29) h8 (Seeds.swap_first h60))
    (fun h121 => Seeds.unit33 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK70 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4))
    (fun h123 => ctx.cK65 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_last h29) (Seeds.swap_first h60) h8)
    (fun h124 => ctx.cK76 (r384 m) (Seeds.swap_last h8) (Seeds.swap_last h60) (Seeds.swap_first h29) h4 (Seeds.swap_first h124))
    (fun h125 => Seeds.unit41 (r2544 m) (Seeds.swap_last h29) h125)

theorem t15948 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h29 : W29 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => ctx.cK70 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_first h4) (Seeds.swap_first h120) (Seeds.swap_last h8))
    (fun h121 => Seeds.unit21 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK66 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h4))
    (fun h123 => ctx.cK59 (r2520 m) h29 (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h4) (Seeds.swap_first h8))
    (fun h124 => ctx.cK61 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_first h4) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h8))
    (fun h125 => Seeds.unit7 (r2544 m) (Seeds.swap_last h29) h125)

theorem t15949 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h29 : W29 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK76 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_last h29) h8 (Seeds.swap_first h63))
    (fun h121 => Seeds.unit11 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK61 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h8) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h4))
    (fun h123 => Seeds.unit10 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => ctx.cK75 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h63) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h125 => Seeds.unit8 (r2550 m) h125 (Seeds.swap_last h29))

theorem t15950 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h29 : W29 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cK65 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) h4)
    (fun h121 => Seeds.unit27 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK59 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h8) (Seeds.swap_first h4))
    (fun h123 => ctx.cK69 (r2904 m) (Seeds.swap_last (Seeds.swap_first h8)) (Seeds.swap_first h64) (Seeds.swap_first h29) (Seeds.swap_last h123) h4)
    (fun h124 => Seeds.unit10 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => Seeds.unit16 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t15951 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) (h29 : W29 m) : False :=
  branch10 m
    (fun h60 => t15947 ctx m h4 h8 h29 h60)
    (fun h61 => t15948 ctx m h4 h8 h29 h61)
    (fun h62 => Seeds.unit33 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h8)))
    (fun h63 => t15949 ctx m h4 h8 h29 h63)
    (fun h64 => t15950 ctx m h4 h8 h29 h64)
    (fun h65 => Seeds.unit41 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_first h65))

theorem t15952 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h8 : W8 m) : False :=
  branch4 m
    (fun h24 => ctx.ct15936 m h4 h8 h24)
    (fun h25 => ctx.ct15941 m h4 h8 h25)
    (fun h26 => Seeds.unit31 (r360 m) h8 h26)
    (fun h27 => Seeds.unit31 (r960 m) h4 h27)
    (fun h28 => t15946 ctx m h4 h8 h28)
    (fun h29 => t15951 ctx m h4 h8 h29)

theorem t15953 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h24 : W24 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit21 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit7 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => ctx.cK59 (r960 m) h4 (Seeds.swap_first h24) (Seeds.swap_last h122) h9 (Seeds.swap_first h61))
    (fun h123 => ctx.cK66 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_first h24) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => ctx.cK70 (r750 m) (Seeds.swap_first h24) h4 h9 (Seeds.swap_first h124) (Seeds.swap_last h61))
    (fun h125 => ctx.cK61 (r750 m) (Seeds.swap_first h24) h4 h9 h125 (Seeds.swap_last h61))

theorem t15954 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h24 : W24 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit20 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit11 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit54 (r750 m) (Seeds.swap_first h24) (Seeds.swap_last h122) (Seeds.swap_last h62))
    (fun h123 => ctx.cK67 (r750 m) (Seeds.swap_first h24) h4 h9 (Seeds.swap_first h123) (Seeds.swap_last h62))
    (fun h124 => ctx.cK71 (r750 m) (Seeds.swap_first h24) h4 h9 (Seeds.swap_first h124) (Seeds.swap_last h62))
    (fun h125 => ctx.cK62 (r750 m) (Seeds.swap_first h24) h4 h9 h125 (Seeds.swap_last h62))

theorem t15955 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h24 : W24 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit16 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit10 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => ctx.cK59 (r1110 m) h122 (Seeds.swap_last h9) (Seeds.swap_last (Seeds.swap_first h24)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h123 => ctx.cK69 (r1848 m) (Seeds.swap_last h64) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last h24))
    (fun h124 => Seeds.unit27 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h64))
    (fun h125 => ctx.cK65 (r750 m) (Seeds.swap_first h24) h4 h9 h125 (Seeds.swap_first h64))

theorem t15956 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h24 : W24 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit19 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit8 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit54 (r1110 m) h122 (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h123 => ctx.cK54 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last h65) (Seeds.swap_first h24) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => Seeds.unit57 (r750 m) h4 h9 (Seeds.swap_first h124) h65)
    (fun h125 => Seeds.unit46 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last h65))

theorem t15957 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h24 : W24 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit9 (r984 m) (Seeds.swap_first h24) h9 (Seeds.swap_first h60))
    (fun h61 => t15953 ctx m h4 h9 h24 h61)
    (fun h62 => t15954 ctx m h4 h9 h24 h62)
    (fun h63 => Seeds.unit54 (r960 m) h4 h9 (Seeds.swap_first h63))
    (fun h64 => t15955 ctx m h4 h9 h24 h64)
    (fun h65 => t15956 ctx m h4 h9 h24 h65)

theorem t15958 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h25 : W25 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit36 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit22 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => ctx.cK71 (r888 m) (Seeds.swap_last h9) h122 (Seeds.swap_last h4) h25 (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h123 => Seeds.unit49 (r2304 m) (Seeds.swap_first h123) (Seeds.swap_first h25) (Seeds.swap_first h60))
    (fun h124 => ctx.cK65 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h125 => ctx.cK62 (r2280 m) (Seeds.swap_first h4) (Seeds.swap_first h25) h125 h60 h9)

theorem t15959 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h25 : W25 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit38 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit34 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit57 (r888 m) h122 (Seeds.swap_last h4) h25 (Seeds.swap_first h62))
    (fun h123 => ctx.cK55 (r2280 m) (Seeds.swap_first h4) (Seeds.swap_first h25) (Seeds.swap_first h123) (Seeds.swap_last h62) h9)
    (fun h124 => ctx.cK74 (r2166 m) (Seeds.swap_first h25) (Seeds.swap_first h4) (Seeds.swap_last h62) (Seeds.swap_last (Seeds.swap_first h124)) h9)
    (fun h125 => ctx.cK67 (r2280 m) (Seeds.swap_first h4) (Seeds.swap_first h25) h125 (Seeds.swap_last h62) h9)

theorem t15960 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h25 : W25 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit34 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit28 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => ctx.cK70 (r888 m) (Seeds.swap_last h9) h122 (Seeds.swap_last h4) h25 h64)
    (fun h123 => ctx.cK54 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_first h25) (Seeds.swap_last h64) h9)
    (fun h124 => Seeds.unit26 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h64))
    (fun h125 => ctx.cK71 (r2280 m) (Seeds.swap_first h4) (Seeds.swap_first h25) h125 (Seeds.swap_last h64) h9)

theorem t15961 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h25 : W25 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit37 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit16 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit51 (r2166 m) (Seeds.swap_first h4) h65 (Seeds.swap_last h122))
    (fun h123 => ctx.cK49 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last h65) (Seeds.swap_first h25) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => Seeds.unit53 (r2208 m) h65 (Seeds.swap_first h4) (Seeds.swap_last (Seeds.swap_first h124)) h9)
    (fun h125 => Seeds.unit20 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last h125))

theorem t15962 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h25 : W25 m) : False :=
  branch10 m
    (fun h60 => t15958 ctx m h4 h9 h25 h60)
    (fun h61 => Seeds.unit39 (r2208 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => t15959 ctx m h4 h9 h25 h62)
    (fun h63 => Seeds.unit55 (r2166 m) (Seeds.swap_first h4) (Seeds.swap_first h63) h9)
    (fun h64 => t15960 ctx m h4 h9 h25 h64)
    (fun h65 => t15961 ctx m h4 h9 h25 h65)

theorem t15963 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h26 : W26 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit30 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit42 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => ctx.cK62 (r888 m) (Seeds.swap_last h9) h122 (Seeds.swap_last h4) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h123 => ctx.cK76 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h60) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => ctx.cK63 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_first h26))
    (fun h125 => ctx.cK78 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h9) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15964 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h26 : W26 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit33 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit41 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => ctx.cK65 (r888 m) (Seeds.swap_last h9) h122 (Seeds.swap_last h4) (Seeds.swap_first h26) h61)
    (fun h123 => ctx.cK70 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => ctx.cK77 (r1608 m) (Seeds.swap_last (Seeds.swap_first h9)) h124 (Seeds.swap_last h4) h61 (Seeds.swap_first h26))
    (fun h125 => ctx.cK76 (r294 m) (Seeds.swap_last h61) (Seeds.swap_last h26) (Seeds.swap_first h4) (Seeds.swap_first h9) (Seeds.swap_last h125))

theorem t15965 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h26 : W26 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit28 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit42 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => ctx.cK61 (r888 m) (Seeds.swap_last h9) h122 (Seeds.swap_last h4) (Seeds.swap_first h26) h64)
    (fun h123 => ctx.cK67 (r1848 m) (Seeds.swap_last h64) (Seeds.swap_last h123) (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h124 => Seeds.unit24 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h64))
    (fun h125 => ctx.cK62 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15966 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h26 : W26 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit31 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit41 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit55 (r888 m) h122 (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h123 => ctx.cK55 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => Seeds.unit52 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h125 => Seeds.unit30 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t15967 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h26 : W26 m) : False :=
  branch10 m
    (fun h60 => t15963 ctx m h4 h9 h26 h60)
    (fun h61 => t15964 ctx m h4 h9 h26 h61)
    (fun h62 => Seeds.unit46 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => Seeds.unit40 (r2310 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h9))
    (fun h64 => t15965 ctx m h4 h9 h26 h64)
    (fun h65 => t15966 ctx m h4 h9 h26 h65)

theorem t15968 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h28 : W28 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit8 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit10 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit11 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h28))
    (fun h123 => ctx.cK75 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h60) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => ctx.cK61 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h125 => ctx.cK76 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last h9) (Seeds.swap_last h60) h4)

theorem t15969 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h28 : W28 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit11 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit8 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit10 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h28))
    (fun h123 => ctx.cK61 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => ctx.cK76 (r1608 m) (Seeds.swap_last (Seeds.swap_first h9)) h124 (Seeds.swap_last h4) h61 h28)
    (fun h125 => ctx.cK75 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h9) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15970 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h28 : W28 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit10 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit11 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit8 (r1134 m) (Seeds.swap_last h122) (Seeds.swap_last h28))
    (fun h123 => ctx.cK76 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_last h28) (Seeds.swap_last h62) h9)
    (fun h124 => ctx.cK75 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_first h62) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h125 => ctx.cK61 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h9) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15971 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h28 : W28 m) : False :=
  branch10 m
    (fun h60 => t15968 ctx m h4 h9 h28 h60)
    (fun h61 => t15969 ctx m h4 h9 h28 h61)
    (fun h62 => t15970 ctx m h4 h9 h28 h62)
    (fun h63 => Seeds.unit6 (r990 m) (Seeds.swap_last h4) (Seeds.swap_last h9) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h64 => Seeds.unit6 (r894 m) (Seeds.swap_last h9) (Seeds.swap_last h28) (Seeds.swap_last h64))
    (fun h65 => Seeds.unit9 (r894 m) (Seeds.swap_last h4) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t15972 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h29 : W29 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit24 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit28 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK67 (r888 m) (Seeds.swap_last h9) h122 (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h123 => ctx.cK61 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_last h29) (Seeds.swap_first h60) h9)
    (fun h124 => ctx.cK62 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h9)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h125 => Seeds.unit42 (r2550 m) h125 (Seeds.swap_last h29))

theorem t15973 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h29 : W29 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit27 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit16 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK69 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_first h4) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_first h9))
    (fun h123 => ctx.cK59 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h9)))
    (fun h124 => ctx.cK65 (r2214 m) (Seeds.swap_last (Seeds.swap_first h61)) h29 (Seeds.swap_first h4) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h9))
    (fun h125 => Seeds.unit10 (r2544 m) (Seeds.swap_last h29) h125)

theorem t15974 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h29 : W29 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit26 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit34 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK54 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last h9) (Seeds.swap_first h4))
    (fun h123 => ctx.cK70 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_last h29) (Seeds.swap_last h62) h9)
    (fun h124 => ctx.cK71 (r3240 m) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last h9) (Seeds.swap_first h4))
    (fun h125 => Seeds.unit28 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h125))

theorem t15975 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h29 : W29 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit22 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h9))
    (fun h121 => Seeds.unit22 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK66 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last h9) (Seeds.swap_first h4))
    (fun h123 => ctx.cK66 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_last h29) (Seeds.swap_last h64) h9)
    (fun h124 => Seeds.unit22 (r1854 m) (Seeds.swap_last h124) (Seeds.swap_last h64))
    (fun h125 => Seeds.unit22 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t15976 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) (h29 : W29 m) : False :=
  branch10 m
    (fun h60 => t15972 ctx m h4 h9 h29 h60)
    (fun h61 => t15973 ctx m h4 h9 h29 h61)
    (fun h62 => t15974 ctx m h4 h9 h29 h62)
    (fun h63 => Seeds.unit6 (r2310 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h9))
    (fun h64 => t15975 ctx m h4 h9 h29 h64)
    (fun h65 => Seeds.unit25 (r894 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t15977 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h9 : W9 m) : False :=
  branch4 m
    (fun h24 => t15957 ctx m h4 h9 h24)
    (fun h25 => t15962 ctx m h4 h9 h25)
    (fun h26 => t15967 ctx m h4 h9 h26)
    (fun h27 => Seeds.unit20 (r966 m) h27 h4)
    (fun h28 => t15971 ctx m h4 h9 h28)
    (fun h29 => t15976 ctx m h4 h9 h29)

theorem t15978 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => ctx.cK50 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h10) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h24)) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h121 => Seeds.unit19 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit19 (r1104 m) (Seeds.swap_last h10) h122)
    (fun h123 => Seeds.unit52 (r750 m) (Seeds.swap_first h24) h4 (Seeds.swap_first h123) h60)
    (fun h124 => Seeds.unit52 (r774 m) (Seeds.swap_last (Seeds.swap_first h24)) h10 (Seeds.swap_first h124) (Seeds.swap_last h60))
    (fun h125 => Seeds.unit50 (r774 m) h10 h4 (Seeds.swap_first h125))

theorem t15979 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => ctx.cK49 (r960 m) h4 (Seeds.swap_first h24) h120 h10 (Seeds.swap_first h61))
    (fun h121 => Seeds.unit17 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit21 (r1104 m) (Seeds.swap_last h10) h122)
    (fun h123 => ctx.cK54 (r750 m) (Seeds.swap_first h24) h4 h10 (Seeds.swap_first h123) (Seeds.swap_last h61))
    (fun h124 => ctx.cK55 (r774 m) (Seeds.swap_last (Seeds.swap_first h24)) h10 h4 (Seeds.swap_first h124) (Seeds.swap_last h61))
    (fun h125 => Seeds.unit49 (r750 m) h4 h10 h125)

theorem t15980 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => ctx.cK49 (r1080 m) h10 (Seeds.swap_last (Seeds.swap_first h24)) (Seeds.swap_last h120) h4 (Seeds.swap_first h62))
    (fun h121 => Seeds.unit21 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit17 (r1104 m) (Seeds.swap_last h10) h122)
    (fun h123 => ctx.cK55 (r750 m) (Seeds.swap_first h24) h4 h10 (Seeds.swap_first h123) (Seeds.swap_last h62))
    (fun h124 => ctx.cK54 (r774 m) (Seeds.swap_last (Seeds.swap_first h24)) h10 h4 (Seeds.swap_first h124) (Seeds.swap_last h62))
    (fun h125 => Seeds.unit49 (r774 m) h10 h4 (Seeds.swap_first h125))

theorem t15981 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK49 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_first h24) (Seeds.swap_last h10) (Seeds.swap_first h63))
    (fun h121 => Seeds.unit16 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit20 (r1104 m) (Seeds.swap_last h10) h122)
    (fun h123 => Seeds.unit37 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit53 (r774 m) h10 h4 (Seeds.swap_first h124) (Seeds.swap_first h63))
    (fun h125 => Seeds.unit51 (r750 m) h4 h10 h125)

theorem t15982 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cK49 (r1104 m) (Seeds.swap_last h10) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h24)) (Seeds.swap_last h4) (Seeds.swap_first h64))
    (fun h121 => Seeds.unit20 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit16 (r1104 m) (Seeds.swap_last h10) h122)
    (fun h123 => Seeds.unit53 (r750 m) h4 h10 (Seeds.swap_first h123) (Seeds.swap_first h64))
    (fun h124 => Seeds.unit37 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h125 => Seeds.unit51 (r774 m) h10 h4 (Seeds.swap_first h125))

theorem t15983 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => ctx.cK50 (r1104 m) (Seeds.swap_last h10) (Seeds.swap_last h120) (Seeds.swap_last (Seeds.swap_first h24)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h65)))
    (fun h121 => Seeds.unit18 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit18 (r1104 m) (Seeds.swap_last h10) h122)
    (fun h123 => ctx.cK57 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last h65) (Seeds.swap_first h24) (Seeds.swap_last h10))
    (fun h124 => ctx.cK57 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h24)) (Seeds.swap_last h4))
    (fun h125 => Seeds.unit44 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t15984 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h24 : W24 m) : False :=
  branch10 m
    (fun h60 => t15978 ctx m h4 h10 h24 h60)
    (fun h61 => t15979 ctx m h4 h10 h24 h61)
    (fun h62 => t15980 ctx m h4 h10 h24 h62)
    (fun h63 => t15981 ctx m h4 h10 h24 h63)
    (fun h64 => t15982 ctx m h4 h10 h24 h64)
    (fun h65 => t15983 ctx m h4 h10 h24 h65)

theorem t15985 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h25 : W25 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit52 (r870 m) h120 (Seeds.swap_last h4) (Seeds.swap_first h25) (Seeds.swap_first h60))
    (fun h121 => Seeds.unit24 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit47 (r1110 m) h122 (Seeds.swap_last h10))
    (fun h123 => Seeds.unit50 (r2304 m) (Seeds.swap_first h123) (Seeds.swap_first h25) (Seeds.swap_first h60))
    (fun h124 => ctx.cK77 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last h4))
    (fun h125 => ctx.cK63 (r2280 m) (Seeds.swap_first h4) (Seeds.swap_first h25) h125 h60 h10)

theorem t15986 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h25 : W25 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK54 (r870 m) h120 (Seeds.swap_last h4) (Seeds.swap_last h10) (Seeds.swap_first h25) (Seeds.swap_last h63))
    (fun h121 => Seeds.unit8 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit46 (r1110 m) h122 (Seeds.swap_last h10))
    (fun h123 => Seeds.unit19 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit57 (r2166 m) (Seeds.swap_first h4) (Seeds.swap_first h63) (Seeds.swap_last (Seeds.swap_first h124)) h10)
    (fun h125 => Seeds.unit54 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h10)))

theorem t15987 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h25 : W25 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cK55 (r870 m) h120 (Seeds.swap_last h4) (Seeds.swap_last h10) (Seeds.swap_first h25) (Seeds.swap_last h64))
    (fun h121 => Seeds.unit30 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit41 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h10)))
    (fun h123 => Seeds.unit52 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_last h64) (Seeds.swap_last h10))
    (fun h124 => Seeds.unit31 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h125 => Seeds.unit55 (r3168 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15988 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h25 : W25 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => ctx.cK57 (r2166 m) (Seeds.swap_first h25) (Seeds.swap_first h4) h65 h120 h10)
    (fun h121 => Seeds.unit18 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit44 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h10)))
    (fun h123 => ctx.cK50 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h10)))
    (fun h124 => ctx.cK57 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h125 => Seeds.unit18 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last h125))

theorem t15989 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h25 : W25 m) : False :=
  branch10 m
    (fun h60 => t15985 ctx m h4 h10 h25 h60)
    (fun h61 => Seeds.unit37 (r2208 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => Seeds.unit53 (r870 m) (Seeds.swap_last h4) (Seeds.swap_last h10) (Seeds.swap_first h25) (Seeds.swap_first h62))
    (fun h63 => t15986 ctx m h4 h10 h25 h63)
    (fun h64 => t15987 ctx m h4 h10 h25 h64)
    (fun h65 => t15988 ctx m h4 h10 h25 h65)

theorem t15990 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h26 : W26 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit52 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h10) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h121 => Seeds.unit47 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit24 (r3024 m) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_first h122))
    (fun h123 => ctx.cK77 (r2886 m) (Seeds.swap_first h26) (Seeds.swap_first h10) (Seeds.swap_last h60) (Seeds.swap_last (Seeds.swap_first h123)) h4)
    (fun h124 => Seeds.unit50 (r3024 m) (Seeds.swap_first h124) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h60)))
    (fun h125 => ctx.cK63 (r3000 m) (Seeds.swap_first h10) (Seeds.swap_first h26) (Seeds.swap_first h125) (Seeds.swap_last h60) h4)

theorem t15991 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h26 : W26 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK55 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h10) (Seeds.swap_last h4) (Seeds.swap_first h26) (Seeds.swap_last h63))
    (fun h121 => Seeds.unit41 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => Seeds.unit30 (r3024 m) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_first h122))
    (fun h123 => Seeds.unit31 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit52 (r3024 m) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_first h124) (Seeds.swap_last h63) (Seeds.swap_last h4))
    (fun h125 => Seeds.unit55 (r2448 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h10)))

theorem t15992 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h26 : W26 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cK54 (r894 m) (Seeds.swap_last h120) (Seeds.swap_last h10) (Seeds.swap_last h4) (Seeds.swap_first h26) (Seeds.swap_last h64))
    (fun h121 => Seeds.unit46 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit8 (r3024 m) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_first h122))
    (fun h123 => Seeds.unit57 (r2886 m) (Seeds.swap_first h10) (Seeds.swap_first h64) (Seeds.swap_last (Seeds.swap_first h123)) h4)
    (fun h124 => Seeds.unit19 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h64)))
    (fun h125 => Seeds.unit54 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t15993 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h26 : W26 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => ctx.cK57 (r2886 m) (Seeds.swap_first h26) (Seeds.swap_first h10) (Seeds.swap_first h65) (Seeds.swap_last h120) h4)
    (fun h121 => Seeds.unit44 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => Seeds.unit18 (r3024 m) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_first h122))
    (fun h123 => ctx.cK57 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_first h65) (Seeds.swap_first h10) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_first h4))
    (fun h124 => ctx.cK50 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h10)) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h125 => Seeds.unit18 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t15994 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) (h26 : W26 m) : False :=
  branch10 m
    (fun h60 => t15990 ctx m h4 h10 h26 h60)
    (fun h61 => Seeds.unit53 (r894 m) (Seeds.swap_last h10) (Seeds.swap_last h4) (Seeds.swap_first h26) (Seeds.swap_first h61))
    (fun h62 => Seeds.unit37 (r2928 m) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last (Seeds.swap_first h62)))
    (fun h63 => t15991 ctx m h4 h10 h26 h63)
    (fun h64 => t15992 ctx m h4 h10 h26 h64)
    (fun h65 => t15993 ctx m h4 h10 h26 h65)

theorem t15995 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h10 : W10 m) : False :=
  branch4 m
    (fun h24 => t15984 ctx m h4 h10 h24)
    (fun h25 => t15989 ctx m h4 h10 h25)
    (fun h26 => t15994 ctx m h4 h10 h26)
    (fun h27 => Seeds.unit19 (r960 m) h4 h27)
    (fun h28 => Seeds.unit19 (r1080 m) h10 h28)
    (fun h29 => Seeds.unit50 (r894 m) (Seeds.swap_last h10) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h29)))

theorem t15996 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h24 : W24 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => ctx.cK57 (r1824 m) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h24)))
    (fun h121 => Seeds.unit31 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit57 (r960 m) (Seeds.swap_first h24) (Seeds.swap_last h122) (Seeds.swap_last h11) h60)
    (fun h123 => Seeds.unit57 (r1800 m) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h123) (Seeds.swap_last h4) (Seeds.swap_last h24))
    (fun h124 => Seeds.unit31 (r1824 m) (Seeds.swap_last h11) h124)
    (fun h125 => ctx.cK77 (r1800 m) h11 (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h4) (Seeds.swap_last h24))

theorem t15997 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h24 : W24 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => ctx.cK55 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_first h24) (Seeds.swap_last h11) (Seeds.swap_first h61))
    (fun h121 => Seeds.unit29 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => ctx.cK70 (r960 m) h4 (Seeds.swap_first h24) (Seeds.swap_last h122) (Seeds.swap_last h11) (Seeds.swap_first h61))
    (fun h123 => ctx.cK67 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_first h24) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit48 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h124))
    (fun h125 => ctx.cK76 (r960 m) h4 (Seeds.swap_first h24) h125 (Seeds.swap_last h11) (Seeds.swap_first h61))

theorem t15998 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h24 : W24 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit53 (r984 m) h120 (Seeds.swap_first h24) (Seeds.swap_last h11) (Seeds.swap_last h62))
    (fun h121 => Seeds.unit33 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit51 (r3144 m) (Seeds.swap_first h122) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h24)))
    (fun h123 => ctx.cK74 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h123) (Seeds.swap_first h24) (Seeds.swap_last h62) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit26 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h124))
    (fun h125 => ctx.cK65 (r3120 m) (Seeds.swap_first h11) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h24) (Seeds.swap_last h4))

theorem t15999 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h24 : W24 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK54 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_first h24) (Seeds.swap_last h11) (Seeds.swap_first h63))
    (fun h121 => Seeds.unit28 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => ctx.cK71 (r960 m) h4 (Seeds.swap_first h24) (Seeds.swap_last h122) (Seeds.swap_last h11) (Seeds.swap_first h63))
    (fun h123 => Seeds.unit34 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit26 (r1830 m) h124 (Seeds.swap_last h11))
    (fun h125 => ctx.cK70 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h4)) h24 h11)

theorem t16000 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h24 : W24 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit52 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_last h11) (Seeds.swap_last h65))
    (fun h121 => Seeds.unit30 (r984 m) (Seeds.swap_last h4) h121)
    (fun h122 => Seeds.unit55 (r3144 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h4))
    (fun h123 => ctx.cK55 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last h65) (Seeds.swap_first h24) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit31 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h125 => Seeds.unit41 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t16001 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h24 : W24 m) : False :=
  branch10 m
    (fun h60 => t15996 ctx m h4 h11 h24 h60)
    (fun h61 => t15997 ctx m h4 h11 h24 h61)
    (fun h62 => t15998 ctx m h4 h11 h24 h62)
    (fun h63 => t15999 ctx m h4 h11 h24 h63)
    (fun h64 => Seeds.unit37 (r1800 m) h11 h64)
    (fun h65 => t16000 ctx m h4 h11 h24 h65)

theorem t16002 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h25 : W25 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit53 (r1824 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_last h25))
    (fun h121 => Seeds.unit26 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => ctx.cK74 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h25) (Seeds.swap_last h4))
    (fun h123 => Seeds.unit51 (r2304 m) (Seeds.swap_first h123) (Seeds.swap_first h25) (Seeds.swap_first h60))
    (fun h124 => Seeds.unit33 (r1824 m) (Seeds.swap_last h11) h124)
    (fun h125 => ctx.cK65 (r2280 m) (Seeds.swap_first h4) (Seeds.swap_first h25) h125 h60 (Seeds.swap_last h11))

theorem t16003 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h25 : W25 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => ctx.cK73 (r3120 m) (Seeds.swap_first h11) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h25) (Seeds.swap_last h4))
    (fun h121 => Seeds.unit38 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit53 (r3120 m) (Seeds.swap_first h62) (Seeds.swap_first h122) (Seeds.swap_last h25) (Seeds.swap_last h4))
    (fun h123 => Seeds.unit53 (r2280 m) (Seeds.swap_first h25) (Seeds.swap_first h123) (Seeds.swap_last h62) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit38 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h124))
    (fun h125 => ctx.cK69 (r3120 m) (Seeds.swap_first h11) (Seeds.swap_first h62) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h25) (Seeds.swap_last h4))

theorem t16004 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h25 : W25 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK69 (r2166 m) (Seeds.swap_first h25) (Seeds.swap_first h4) (Seeds.swap_first h63) h120 (Seeds.swap_first h11))
    (fun h121 => Seeds.unit10 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => ctx.cK65 (r2166 m) (Seeds.swap_first h25) (Seeds.swap_first h4) (Seeds.swap_first h63) (Seeds.swap_last h122) (Seeds.swap_first h11))
    (fun h123 => Seeds.unit16 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit27 (r1830 m) h124 (Seeds.swap_last h11))
    (fun h125 => ctx.cK59 (r2574 m) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h11)))

theorem t16005 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h25 : W25 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit53 (r2166 m) (Seeds.swap_first h4) h65 h120 (Seeds.swap_first h11))
    (fun h121 => Seeds.unit20 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => Seeds.unit51 (r2208 m) h65 (Seeds.swap_first h4) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => ctx.cK49 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h11))
    (fun h124 => Seeds.unit37 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h125 => Seeds.unit16 (r2568 m) (Seeds.swap_last h65) (Seeds.swap_last h125))

theorem t16006 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h25 : W25 m) : False :=
  branch10 m
    (fun h60 => t16002 ctx m h4 h11 h25 h60)
    (fun h61 => Seeds.unit38 (r2208 m) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h61)))
    (fun h62 => t16003 ctx m h4 h11 h25 h62)
    (fun h63 => t16004 ctx m h4 h11 h25 h63)
    (fun h64 => Seeds.unit38 (r1800 m) h11 h64)
    (fun h65 => t16005 ctx m h4 h11 h25 h65)

theorem t16007 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h26 : W26 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => ctx.cK55 (r1824 m) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_first h26))
    (fun h121 => Seeds.unit48 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => ctx.cK67 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4))
    (fun h123 => ctx.cK70 (r1800 m) h11 (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h123) (Seeds.swap_last h4) (Seeds.swap_first h26))
    (fun h124 => Seeds.unit29 (r1824 m) (Seeds.swap_last h11) h124)
    (fun h125 => ctx.cK76 (r1800 m) h11 (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last h4) (Seeds.swap_first h26))

theorem t16008 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h26 : W26 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => ctx.cK74 (r1614 m) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h11) (Seeds.swap_last h4) (Seeds.swap_first h61) (Seeds.swap_first h26))
    (fun h121 => Seeds.unit47 (r2304 m) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h121))
    (fun h122 => ctx.cK71 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h26) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h4))
    (fun h123 => ctx.cK71 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit47 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h124))
    (fun h125 => ctx.cK75 (r408 m) (Seeds.swap_last h26) (Seeds.swap_last h61) (Seeds.swap_first h11) (Seeds.swap_first h4) (Seeds.swap_first h125))

theorem t16009 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h26 : W26 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK67 (r1824 m) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h63) (Seeds.swap_last h4) (Seeds.swap_first h26))
    (fun h121 => Seeds.unit42 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK62 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h26) (Seeds.swap_last h63) (Seeds.swap_last h4))
    (fun h123 => Seeds.unit28 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit24 (r1830 m) h124 (Seeds.swap_last h11))
    (fun h125 => ctx.cK61 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h26)) h11)

theorem t16010 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h26 : W26 m) (h65 : W65 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit57 (r2928 m) (Seeds.swap_first h65) (Seeds.swap_first h11) (Seeds.swap_last h120) (Seeds.swap_first h4))
    (fun h121 => Seeds.unit46 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => Seeds.unit54 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h4))
    (fun h123 => ctx.cK54 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_last (Seeds.swap_first h26)) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit19 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h125 => Seeds.unit8 (r3288 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t16011 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h26 : W26 m) : False :=
  branch10 m
    (fun h60 => t16007 ctx m h4 h11 h26 h60)
    (fun h61 => t16008 ctx m h4 h11 h26 h61)
    (fun h62 => Seeds.unit38 (r2934 m) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h26)))
    (fun h63 => t16009 ctx m h4 h11 h26 h63)
    (fun h64 => Seeds.unit34 (r1800 m) h11 h64)
    (fun h65 => t16010 ctx m h4 h11 h26 h65)

theorem t16012 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h28 : W28 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => ctx.cK54 (r1824 m) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4) (Seeds.swap_first h28))
    (fun h121 => Seeds.unit26 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit34 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h123 => ctx.cK71 (r1800 m) h11 (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h123) (Seeds.swap_last h4) (Seeds.swap_first h28))
    (fun h124 => Seeds.unit28 (r1824 m) (Seeds.swap_last h11) h124)
    (fun h125 => ctx.cK70 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last h60) h4)

theorem t16013 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h28 : W28 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => ctx.cK67 (r984 m) (Seeds.swap_last h4) h120 (Seeds.swap_last h28) (Seeds.swap_last h11) (Seeds.swap_first h61))
    (fun h121 => Seeds.unit24 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit28 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h123 => ctx.cK62 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last (Seeds.swap_first h4)) (Seeds.swap_first h61) (Seeds.swap_last h28) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit42 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h125 => ctx.cK61 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h61)) h4)

theorem t16014 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h28 : W28 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => ctx.cK69 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_first h11) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h4))
    (fun h121 => Seeds.unit27 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit16 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h123 => ctx.cK65 (r2910 m) (Seeds.swap_first h62) (Seeds.swap_first h11) (Seeds.swap_first h28) (Seeds.swap_last h123) (Seeds.swap_first h4))
    (fun h124 => Seeds.unit10 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h124))
    (fun h125 => ctx.cK59 (r3270 m) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h4)))

theorem t16015 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h28 : W28 m) (h63 : W63 m) : False :=
  branch20 m
    (fun h120 => ctx.cK66 (r1824 m) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h63) (Seeds.swap_last h4) (Seeds.swap_first h28))
    (fun h121 => Seeds.unit22 (r990 m) h121 (Seeds.swap_last h4))
    (fun h122 => Seeds.unit22 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h123 => Seeds.unit22 (r2454 m) (Seeds.swap_last (Seeds.swap_first h123)) (Seeds.swap_last (Seeds.swap_first h63)))
    (fun h124 => Seeds.unit22 (r1830 m) h124 (Seeds.swap_last h11))
    (fun h125 => ctx.cK66 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h63)) h4)

theorem t16016 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h28 : W28 m) : False :=
  branch10 m
    (fun h60 => t16012 ctx m h4 h11 h28 h60)
    (fun h61 => t16013 ctx m h4 h11 h28 h61)
    (fun h62 => t16014 ctx m h4 h11 h28 h62)
    (fun h63 => t16015 ctx m h4 h11 h28 h63)
    (fun h64 => Seeds.unit35 (r1800 m) h11 h64)
    (fun h65 => Seeds.unit6 (r3054 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h4))

theorem t16017 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h29 : W29 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit52 (r1824 m) (Seeds.swap_last h11) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_last h4) (Seeds.swap_last (Seeds.swap_first h29)))
    (fun h121 => Seeds.unit31 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK55 (r3030 m) (Seeds.swap_first h122) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h60)) (Seeds.swap_last h4))
    (fun h123 => Seeds.unit55 (r2304 m) (Seeds.swap_first h123) (Seeds.swap_last h29) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit30 (r1824 m) (Seeds.swap_last h11) h124)
    (fun h125 => Seeds.unit41 (r2550 m) h125 (Seeds.swap_last h29))

theorem t16018 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h29 : W29 m) (h61 : W61 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit57 (r2214 m) h29 (Seeds.swap_first h4) (Seeds.swap_first h120) (Seeds.swap_first h11))
    (fun h121 => Seeds.unit19 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK54 (r3054 m) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_last (Seeds.swap_first h61)) (Seeds.swap_last h4))
    (fun h123 => Seeds.unit54 (r2430 m) (Seeds.swap_first h123) (Seeds.swap_last h29) (Seeds.swap_last h11))
    (fun h124 => Seeds.unit46 (r3150 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h11)))
    (fun h125 => Seeds.unit8 (r2544 m) (Seeds.swap_last h29) h125)

theorem t16019 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h29 : W29 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit53 (r2910 m) (Seeds.swap_first h11) (Seeds.swap_first h29) (Seeds.swap_last (Seeds.swap_first h120)) (Seeds.swap_first h4))
    (fun h121 => Seeds.unit37 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h4)))
    (fun h122 => ctx.cK49 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_last (Seeds.swap_first h122)) (Seeds.swap_last (Seeds.swap_first h62)) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h4))
    (fun h123 => Seeds.unit51 (r2934 m) (Seeds.swap_first h29) (Seeds.swap_first h11) (Seeds.swap_last (Seeds.swap_first h123)))
    (fun h124 => Seeds.unit20 (r3144 m) (Seeds.swap_last (Seeds.swap_first h11)) (Seeds.swap_first h124))
    (fun h125 => Seeds.unit16 (r3264 m) (Seeds.swap_last (Seeds.swap_first h29)) (Seeds.swap_first h125))

theorem t16020 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) (h29 : W29 m) : False :=
  branch10 m
    (fun h60 => t16017 ctx m h4 h11 h29 h60)
    (fun h61 => t16018 ctx m h4 h11 h29 h61)
    (fun h62 => t16019 ctx m h4 h11 h29 h62)
    (fun h63 => Seeds.unit9 (r2310 m) (Seeds.swap_last h29) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h11))
    (fun h64 => Seeds.unit36 (r1800 m) h11 h64)
    (fun h65 => Seeds.unit45 (r3246 m) (Seeds.swap_first h65) (Seeds.swap_first h29))

theorem t16021 (ctx : Inputs G) (m : Model G) (h4 : W4 m) (h11 : W11 m) : False :=
  branch4 m
    (fun h24 => t16001 ctx m h4 h11 h24)
    (fun h25 => t16006 ctx m h4 h11 h25)
    (fun h26 => t16011 ctx m h4 h11 h26)
    (fun h27 => Seeds.unit37 (r960 m) h4 h27)
    (fun h28 => t16016 ctx m h4 h11 h28)
    (fun h29 => t16020 ctx m h4 h11 h29)

theorem t16022 (ctx : Inputs G) (m : Model G) (h4 : W4 m) : False :=
  branch1 m
    (fun h6 => ctx.ct15905 m h4 h6)
    (fun h7 => ctx.ct15931 m h4 h7)
    (fun h8 => t15952 ctx m h4 h8)
    (fun h9 => t15977 ctx m h4 h9)
    (fun h10 => t15995 ctx m h4 h10)
    (fun h11 => t16021 ctx m h4 h11)

theorem t16023 (ctx : Inputs G) (m : Model G) (h5 : W5 m) (h6 : W6 m) (h25 : W25 m) (h60 : W60 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit49 (r1680 m) (Seeds.swap_first h60) (Seeds.swap_first h120) h6)
    (fun h121 => Seeds.unit56 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h5)) (Seeds.swap_first h60) (Seeds.swap_first h6))
    (fun h122 => ctx.cK76 (r1470 m) (Seeds.swap_first h60) h5 h6 (Seeds.swap_first h122) (Seeds.swap_last h25))
    (fun h123 => Seeds.unit23 (r1704 m) (Seeds.swap_last h5) h123)
    (fun h124 => ctx.cK61 (r1680 m) h5 (Seeds.swap_first h60) (Seeds.swap_last h124) h6 (Seeds.swap_first h25))
    (fun h125 => ctx.cK75 (r1680 m) h5 (Seeds.swap_first h60) (Seeds.swap_last h125) h6 (Seeds.swap_first h25))

theorem t16024 (ctx : Inputs G) (m : Model G) (h5 : W5 m) (h6 : W6 m) (h25 : W25 m) (h62 : W62 m) : False :=
  branch20 m
    (fun h120 => ctx.cK65 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) (Seeds.swap_last h6) (Seeds.swap_first h5) (Seeds.swap_last (Seeds.swap_first h120)))
    (fun h121 => Seeds.unit55 (r414 m) (Seeds.swap_last h25) (Seeds.swap_last h6) (Seeds.swap_last (Seeds.swap_first h121)))
    (fun h122 => ctx.cK63 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) (Seeds.swap_last h6) (Seeds.swap_first h5) (Seeds.swap_last (Seeds.swap_first h122)))
    (fun h123 => Seeds.unit46 (r2424 m) (Seeds.swap_last (Seeds.swap_first h5)) (Seeds.swap_first h123))
    (fun h124 => ctx.cK62 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) (Seeds.swap_last h6) (Seeds.swap_first h5) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h125 => ctx.cK61 (r414 m) (Seeds.swap_last h62) (Seeds.swap_last h25) (Seeds.swap_last h6) (Seeds.swap_first h5) (Seeds.swap_last (Seeds.swap_first h125)))

theorem t16025 (ctx : Inputs G) (m : Model G) (h5 : W5 m) (h6 : W6 m) (h25 : W25 m) (h64 : W64 m) : False :=
  branch20 m
    (fun h120 => ctx.cK62 (r1704 m) (Seeds.swap_last h5) (Seeds.swap_first h120) (Seeds.swap_last h64) (Seeds.swap_first h6) (Seeds.swap_first h25))
    (fun h121 => ctx.cK63 (r2310 m) (Seeds.swap_first h121) (Seeds.swap_last (Seeds.swap_first h5)) (Seeds.swap_first h25) (Seeds.swap_last h64) (Seeds.swap_first h6))
    (fun h122 => ctx.cK78 (r3168 m) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_first h122) (Seeds.swap_last h6) (Seeds.swap_last (Seeds.swap_first h25)) h5)
    (fun h123 => Seeds.unit30 (r1710 m) h123 (Seeds.swap_last h5))
    (fun h124 => Seeds.unit42 (r1848 m) (Seeds.swap_last h64) (Seeds.swap_last h124))
    (fun h125 => ctx.cK76 (r3294 m) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h64)) (Seeds.swap_last (Seeds.swap_first h25)) (Seeds.swap_last (Seeds.swap_first h6)) (Seeds.swap_last (Seeds.swap_first h5)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t16022 ctx, t16023 ctx, t16024 ctx, t16025 ctx⟩

end SevenDirections.Checked.B207
