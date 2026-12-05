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
import FourLabels41
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 26. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B25

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL8 : ∀ m : Model G, W0 m → W8 m → W16 m → W71 m → False
  cL6 : ∀ m : Model G, W0 m → W8 m → W125 m → W158 m → False
  cL14 : ∀ m : Model G, W0 m → W8 m → W17 m → W47 m → False
  cK55 : ∀ m : Model G, W0 m → W7 m → W25 m → W64 m → W121 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL47 : ∀ m : Model G, W0 m → W7 m → W14 m → W99 m → W121 m → False
  cL263 : ∀ m : Model G, W0 m → W7 m → W16 m → W44 m → W123 m → False
  cL119 : ∀ m : Model G, W0 m → W7 m → W27 m → W68 m → W183 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL115 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W128 m → False
  cL128 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → W160 m → False
  cL66 : ∀ m : Model G, W0 m → W7 m → W29 m → W128 m → W138 m → False
  cL165 : ∀ m : Model G, W0 m → W7 m → W29 m → W138 m → W182 m → False
  cL74 : ∀ m : Model G, W0 m → W7 m → W44 m → W121 m → W139 m → False
  cL70 : ∀ m : Model G, W0 m → W8 m → W44 m → W70 m → W138 m → False
  cL143 : ∀ m : Model G, W0 m → W11 m → W44 m → W130 m → W159 m → False
  cL276 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W64 m → W125 m → False
  cL286 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W138 m → W157 m → False
  cL203 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W45 m → W126 m → False
  cL242 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W66 m → W101 m → False
  cL219 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W81 m → W122 m → False
  cL186 : ∀ m : Model G, W0 m → W7 m → W14 m → W43 m → W67 m → W129 m → False
  cL121 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W64 m → W130 m → False
  cL232 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W69 m → W130 m → False
  cL197 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W124 m → False
  ct2012 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W61 m → W69 m → W124 m → W126 m → W160 m → False
  ct2014 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W31 m → W42 m → W61 m → W69 m → W125 m → W126 m → W160 m → W182 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  cL103 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W126 m → W160 m → False
  cL134 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W67 m → W124 m → False
  ct2094 : ∀ m : Model G, W0 m → W7 m → W16 m → W25 m → W33 m → W45 m → W131 m → False

theorem t2015 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h125 : W125 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit0 (r1688 m) h69 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => ctx.ct2014 m h0 h7 h16 h28 h31 h42 h61 h69 h125 h126 h160 h182)
    (fun h183 => Seeds.unit0 (r2558 m) h125 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => ctx.cL165 (r2414 m) (Seeds.swap_first h69) (Seeds.swap_first h61) (Seeds.swap_last (Seeds.swap_first h185)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h42))

theorem t2016 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h61 : W61 m) (h69 : W69 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit6 (r30 m) (Seeds.swap_last h0) (Seeds.swap_last h61) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => ctx.ct2012 m h0 h7 h16 h28 h31 h42 h61 h69 h124 h126 h160)
    (fun h125 => t2015 ctx m h0 h7 h16 h28 h31 h42 h61 h69 h125 h126 h160)

theorem t2017 (_ctx : Inputs G) (m : Model G) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h80 : W80 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h98 => Seeds.unit0 (r512 m) h80 h98)
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2018 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h65 : W65 m) (h69 : W69 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit59 (r472 m) h126 (Seeds.swap_last h79) (Seeds.swap_first h69) h42 (Seeds.swap_first h65))
    (fun h80 => t2017 ctx m h16 h28 h31 h65 h80 h160)
    (fun h81 => Seeds.unit6 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last (Seeds.swap_first h81)))
    (fun h82 => Seeds.unit61 (r1396 m) h31 h16 (Seeds.swap_first h0) h69 (Seeds.swap_last (Seeds.swap_first h82)))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2019 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h69 : W69 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => t2016 ctx m h0 h7 h16 h28 h31 h42 h61 h69 h126 h160)
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2018 ctx m h0 h7 h16 h28 h31 h42 h65 h69 h126 h160)

theorem t2020 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit66 (r301 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h180) (Seeds.swap_first h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.six67 (r876 m) h160 h126 (Seeds.swap_first h98) h124 (Seeds.swap_last h28) (Seeds.swap_last h180) (Seeds.swap_first h7))
    (fun h125 => Seeds.unit100 (r3473 m) h180 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h70)))

theorem t2021 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r248 m) h31 h96)
    (fun h97 => Seeds.unit0 (r392 m) h79 h97)
    (fun h98 => t2020 ctx m h0 h7 h16 h28 h70 h98 h126 h160 h180)
    (fun h99 => Seeds.unit72 (r2094 m) (Seeds.swap_first h0) h99 (Seeds.swap_last h28) h180 (Seeds.swap_first h7))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2022 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h70 : W70 m) (h79 : W79 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t2021 ctx m h0 h7 h16 h28 h31 h70 h79 h126 h160 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit60 (r1324 m) h31 h79 h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit66 (r1111 m) (Seeds.swap_first h31) (Seeds.swap_first h79) h185 h160)

theorem t2023 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => ctx.cL165 (r252 m) h31 (Seeds.swap_last h0) (Seeds.swap_first h70) (Seeds.swap_first h121) (Seeds.swap_last h139))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.six14 (r1250 m) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h28) h7 (Seeds.swap_last h126) (Seeds.swap_first h124) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h125 => Seeds.unit100 (r3473 m) h180 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h70)))

theorem t2024 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t2023 ctx m h0 h7 h16 h28 h31 h42 h70 h81 h126 h139 h160 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.five22 (r1500 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h139) (Seeds.swap_first h183) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h31))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit100 (r1798 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))

theorem t2025 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit66 (r205 m) (Seeds.swap_first h28) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h180) (Seeds.swap_first h65))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit0 (r1934 m) h70 (Seeds.swap_last h182))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.unit100 (r1798 m) (Seeds.swap_first h185) (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last h81) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h160))

theorem t2026 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit111 (r2048 m) h81 (Seeds.swap_last h143) h42 (Seeds.swap_first h126) h61 (Seeds.swap_last h160))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit66 (r481 m) h63 (Seeds.swap_first h160) (Seeds.swap_first h143) h81)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2025 ctx m h7 h28 h31 h65 h70 h81 h126 h160)

theorem t2027 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2024 ctx m h0 h7 h16 h28 h31 h42 h70 h81 h126 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.five3 (r3372 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h143 => t2026 ctx m h0 h7 h28 h31 h42 h70 h81 h126 h143 h160)

theorem t2028 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h70 : W70 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2022 ctx m h0 h7 h16 h28 h31 h70 h79 h126 h160)
    (fun h80 => Seeds.unit66 (r2215 m) (Seeds.swap_first h126) h42 (Seeds.swap_last h80) (Seeds.swap_last h70))
    (fun h81 => t2027 ctx m h0 h7 h16 h28 h31 h42 h70 h81 h126 h160)
    (fun h82 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2029 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h42 : W42 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r242 m) h31 h67)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2019 ctx m h0 h7 h16 h28 h31 h42 h69 h126 h160)
    (fun h70 => t2028 ctx m h0 h7 h16 h28 h31 h42 h70 h126 h160)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2030 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h121 : W121 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.six62 (r1856 m) (Seeds.swap_last h47) (Seeds.swap_first h31) h180 (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => ctx.cL47 (r878 m) h126 h121 (Seeds.swap_first h0) (Seeds.swap_last (Seeds.swap_first h47)) h182)
    (fun h183 => ctx.cL47 (r992 m) h121 h126 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h47) h183)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.six14 (r840 m) h185 h28 h160 (Seeds.swap_last h16) (Seeds.swap_last h47) h139 h121)

theorem t2031 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h121 : W121 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2030 ctx m h0 h7 h16 h28 h31 h47 h121 h126 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit61 (r2043 m) h121 h141 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h160) h47)
    (fun h142 => Seeds.five3 (r3372 m) (Seeds.swap_last (Seeds.swap_first h160)) (Seeds.swap_last (Seeds.swap_first h142)) (Seeds.swap_last h7) (Seeds.swap_last h31))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2032 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h47 : W47 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => t2031 ctx m h0 h7 h16 h28 h31 h47 h121 h126 h160)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h125 => ctx.cL143 (r1598 m) (Seeds.swap_first h126) (Seeds.swap_last h125) (Seeds.swap_first h7) (Seeds.swap_first h31) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t2033 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h31 : W31 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t2029 ctx m h0 h7 h16 h28 h31 h42 h126 h160)
    (fun h43 => ctx.cL20 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h31)) (Seeds.swap_last (Seeds.swap_first h43)))
    (fun h44 => Seeds.unit6 (r324 m) (Seeds.swap_last h31) (Seeds.swap_last h44) (Seeds.swap_last h160))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t2032 ctx m h0 h7 h16 h28 h31 h47 h126 h160)

theorem t2034 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit83 (r2859 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h28)))
    (fun h80 => Seeds.six73 (r1014 m) h126 (Seeds.swap_last h80) (Seeds.swap_first h69) (Seeds.swap_last h28) (Seeds.swap_last h65) h143 (Seeds.swap_first h43))
    (fun h81 => Seeds.five2 (r410 m) h96 h43 (Seeds.swap_first h81) (Seeds.swap_first h69))
    (fun h82 => Seeds.unit83 (r623 m) (Seeds.swap_first h82) (Seeds.swap_first h160) h32 (Seeds.swap_last h0) h16 (Seeds.swap_first h69))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2035 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit100 (r2395 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h96)) h65 h16)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t2034 ctx m h0 h7 h16 h28 h32 h43 h65 h69 h96 h126 h143 h160)

theorem t2036 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h69 : W69 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit0 (r1740 m) (Seeds.swap_last h63) (Seeds.swap_last h69))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2035 ctx m h0 h7 h16 h28 h32 h43 h65 h69 h96 h126 h160)

theorem t2037 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h43 : W43 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => Seeds.unit0 (r272 m) h67 h96)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => t2036 ctx m h0 h7 h16 h28 h32 h43 h69 h96 h126 h160)
    (fun h70 => ctx.cL121 (r3606 m) (Seeds.swap_first h32) (Seeds.swap_first h16) (Seeds.swap_last h43) (Seeds.swap_first h70) (Seeds.swap_last h126) h28)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2038 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h96 : W96 m) (h139 : W139 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.six6 (r2600 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_first h96) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h0)))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => Seeds.unit100 (r2395 m) (Seeds.swap_last (Seeds.swap_first h32)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h96)) h65 h16)

theorem t2039 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2038 ctx m h0 h7 h16 h28 h32 h47 h96 h139)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.six37 (r3606 m) (Seeds.swap_last h126) (Seeds.swap_first h47) (Seeds.swap_first h160) (Seeds.swap_last h96) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2040 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cK55 (r488 m) h32 (Seeds.swap_last h42) (Seeds.swap_last h96) h28 (Seeds.swap_first h160))
    (fun h43 => t2037 ctx m h0 h7 h16 h28 h32 h43 h96 h126 h160)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t2039 ctx m h0 h7 h16 h28 h32 h47 h96 h126 h160)

theorem t2041 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h81 : W81 m) (h97 : W97 m) (h126 : W126 m) (h143 : W143 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL276 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h97 (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h126))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL8 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_first h81) (Seeds.swap_first h69))
    (fun h70 => ctx.cL70 (r444 m) (Seeds.swap_last h97) h42 (Seeds.swap_last h7) (Seeds.swap_first h70) h143)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2042 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h42 : W42 m) (h81 : W81 m) (h97 : W97 m) (h126 : W126 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => t2041 ctx m h0 h7 h16 h32 h42 h81 h97 h126 h143)

theorem t2043 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h16 : W16 m) (h32 : W32 m) (h82 : W82 m) (h97 : W97 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => ctx.cL276 (r318 m) (Seeds.swap_last h67) (Seeds.swap_last h32) h97 (Seeds.swap_last h0) (Seeds.swap_first h16) (Seeds.swap_first h126))
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => Seeds.unit83 (r623 m) (Seeds.swap_first h82) (Seeds.swap_first h160) h32 (Seeds.swap_last h0) h16 (Seeds.swap_first h69))
    (fun h70 => Seeds.unit0 (r1980 m) (Seeds.swap_last h70) (Seeds.swap_last h82))
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2044 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h42 : W42 m) (h97 : W97 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => t2042 ctx m h0 h7 h16 h32 h42 h81 h97 h126)
    (fun h82 => t2043 ctx m h0 h16 h32 h82 h97 h126 h160)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2045 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h97 : W97 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.unit66 (r1863 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h97) (Seeds.swap_first h80))
    (fun h81 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h82 => ctx.cL186 (r3720 m) (Seeds.swap_first h16) (Seeds.swap_first h32) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_first h160) (Seeds.swap_first h82) h7)
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2046 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h47 : W47 m) (h97 : W97 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit66 (r1465 m) h139 h97 (Seeds.swap_last h32) (Seeds.swap_last h16))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t2045 ctx m h7 h16 h28 h32 h47 h97 h141 h160)
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2047 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h97 : W97 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t2044 ctx m h0 h7 h16 h28 h32 h42 h97 h126 h160)
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t2046 ctx m h7 h16 h28 h32 h47 h97 h126 h160)

theorem t2048 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h32 : W32 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t2040 ctx m h0 h7 h16 h28 h32 h96 h126 h160)
    (fun h97 => t2047 ctx m h0 h7 h16 h28 h32 h97 h126 h160)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit61 (r3542 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h99) (Seeds.swap_last h32) (Seeds.swap_first h0))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2049 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h67 : W67 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.six5 (r804 m) (Seeds.swap_last h67) (Seeds.swap_first h0) (Seeds.swap_first h160) (Seeds.swap_last h121) h33 h16)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => ctx.cL197 m h0 h7 h16 h28 h67 h124)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2050 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => Seeds.unit80 (r3066 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h98) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h81) (Seeds.swap_last h160) (Seeds.swap_first h139))
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2049 ctx m h0 h7 h16 h28 h33 h65 h67 h126 h160)

theorem t2051 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2050 ctx m h0 h7 h16 h28 h33 h67 h81 h98 h126 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit82 (r4862 m) (Seeds.swap_first h0) (Seeds.swap_last h16) (Seeds.swap_first h126) (Seeds.swap_first h67) (Seeds.swap_first h33) (Seeds.swap_last h142))
    (fun h143 => ctx.cL232 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_first h143) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_last h81))

theorem t2052 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t2051 ctx m h0 h7 h16 h28 h33 h43 h67 h81 h98 h126 h160)
    (fun h82 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2053 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h67 : W67 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => Seeds.unit0 (r368 m) h43 h97)
    (fun h98 => t2052 ctx m h0 h7 h16 h28 h33 h43 h67 h98 h126 h160)
    (fun h99 => Seeds.unit6 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2054 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h67 : W67 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.six5 (r992 m) (Seeds.swap_first h67) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_first h42) (Seeds.swap_last (Seeds.swap_first h0)) h126)
    (fun h43 => t2053 ctx m h0 h7 h16 h28 h33 h43 h67 h126 h160)
    (fun h44 => ctx.cL128 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h28) (Seeds.swap_first h44) h7)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => ctx.cL197 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 h126 (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h47)))

theorem t2055 (_ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.six75 (r2720 m) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last h160) (Seeds.swap_last h183) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last (Seeds.swap_first h7)))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.six1 (r798 m) (Seeds.swap_last (Seeds.swap_first h185)) h81 h16 h28 (Seeds.swap_last h126) (Seeds.swap_last h139))

theorem t2056 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h81 : W81 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2055 ctx m h0 h7 h16 h28 h33 h43 h70 h81 h96 h126 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit6 (r180 m) (Seeds.swap_last h7) (Seeds.swap_last h43) (Seeds.swap_last h141))
    (fun h142 => Seeds.five3 (r1208 m) (Seeds.swap_first h160) (Seeds.swap_first h142) h7 (Seeds.swap_last h96))
    (fun h143 => ctx.cL197 (r2894 m) (Seeds.swap_first h43) (Seeds.swap_first h28) (Seeds.swap_last h7) h96 h143 h33)

theorem t2057 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h43 : W43 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r362 m) h43 h79)
    (fun h80 => Seeds.unit100 (r3234 m) (Seeds.swap_last (Seeds.swap_first h80)) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_first h28) h70)
    (fun h81 => t2056 ctx m h0 h7 h16 h28 h33 h43 h70 h81 h96 h126 h160)
    (fun h82 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2058 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => ctx.cL14 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h126)) h183 h139)
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.six4 (r840 m) (Seeds.swap_last h16) h33 h160 h185 h139 h28 (Seeds.swap_last h47))

theorem t2059 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h47 : W47 m) (h63 : W63 m) (h126 : W126 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit61 (r2043 m) h121 h141 (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_first h160) h47)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.unit66 (r159 m) (Seeds.swap_first h47) (Seeds.swap_last h124) (Seeds.swap_first h126) (Seeds.swap_first h16))
    (fun h125 => ctx.cL165 (r2448 m) (Seeds.swap_last (Seeds.swap_first h63)) (Seeds.swap_last h125) (Seeds.swap_last h0) h141 h47)

theorem t2060 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h47 : W47 m) (h63 : W63 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2058 ctx m h0 h7 h16 h28 h33 h47 h70 h96 h126 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t2059 ctx m h0 h7 h16 h28 h47 h63 h126 h141 h160)
    (fun h142 => Seeds.five3 (r1208 m) (Seeds.swap_first h160) (Seeds.swap_first h142) h7 (Seeds.swap_last h96))
    (fun h143 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2061 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h63 : W63 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL20 (r2718 m) (Seeds.swap_last h160) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_last (Seeds.swap_first h42)))
    (fun h43 => t2057 ctx m h0 h7 h16 h28 h33 h43 h70 h96 h126 h160)
    (fun h44 => ctx.cL128 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h28) (Seeds.swap_first h44) h7)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => t2060 ctx m h0 h7 h16 h28 h33 h47 h63 h70 h96 h126 h160)

theorem t2062 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.six4 (r2916 m) (Seeds.swap_first h65) h185 (Seeds.swap_last (Seeds.swap_first h160)) h33 (Seeds.swap_first h28) (Seeds.swap_first h139) (Seeds.swap_last h121))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.six66 (r890 m) (Seeds.swap_last h126) h33 (Seeds.swap_first h160) h28 h124 h139 h185)
    (fun h125 => Seeds.unit0 (r2520 m) h65 h125)

theorem t2063 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) (h185 : W185 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2062 ctx m h0 h7 h28 h33 h65 h126 h139 h160 h185)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => ctx.cL70 (r1968 m) (Seeds.swap_last h70) (Seeds.swap_last (Seeds.swap_first h126)) (Seeds.swap_last h141) (Seeds.swap_last h65) (Seeds.swap_first h160))
    (fun h142 => Seeds.five3 (r1208 m) (Seeds.swap_first h160) (Seeds.swap_first h142) h7 (Seeds.swap_last h96))
    (fun h143 => Seeds.unit0 (r3398 m) h143 (Seeds.swap_last h185))

theorem t2064 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h65 : W65 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r1342 m) h7 (Seeds.swap_last h96) (Seeds.swap_last h180))
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => t2063 ctx m h0 h7 h16 h28 h33 h65 h70 h96 h126 h160 h185)

theorem t2065 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h96 : W96 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r278 m) h61 (Seeds.swap_last h96))
    (fun h62 => Seeds.unit6 (r1080 m) h28 (Seeds.swap_first h0) (Seeds.swap_first h62))
    (fun h63 => t2061 ctx m h0 h7 h16 h28 h33 h63 h70 h96 h126 h160)
    (fun h64 => Seeds.unit52 (r1806 m) h64 (Seeds.swap_last (Seeds.swap_first h7)) h0 (Seeds.swap_first h28))
    (fun h65 => t2064 ctx m h0 h7 h16 h28 h33 h65 h70 h96 h126 h160)

theorem t2066 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h81 : W81 m) (h97 : W97 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => Seeds.six4 (r3326 m) (Seeds.swap_first h97) (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h139)) (Seeds.swap_first h42))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => ctx.cL128 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h28) (Seeds.swap_first h44) h7)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.six66 (r1286 m) (Seeds.swap_last h16) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h7) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h139) (Seeds.swap_last (Seeds.swap_first h81)))

theorem t2067 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h81 : W81 m) (h97 : W97 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2066 ctx m h0 h7 h16 h28 h33 h81 h97 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => ctx.cL66 (r2676 m) h160 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_first h97) (Seeds.swap_first h142) (Seeds.swap_first h16))
    (fun h143 => ctx.cL70 (r3846 m) (Seeds.swap_first h70) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h143)) (Seeds.swap_last h97) (Seeds.swap_first h7))

theorem t2068 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h97 : W97 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r392 m) h79 h97)
    (fun h80 => Seeds.five40 (r530 m) (Seeds.swap_last h97) (Seeds.swap_first h70) (Seeds.swap_last h80) h28 (Seeds.swap_last h126))
    (fun h81 => t2067 ctx m h0 h7 h16 h28 h33 h70 h81 h97 h126 h160)
    (fun h82 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2069 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h141 : W141 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => ctx.cL242 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h160 (Seeds.swap_last (Seeds.swap_first h42)) h141)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL128 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h28) (Seeds.swap_first h44) h7)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.five36 (r320 m) h98 (Seeds.swap_last h0) (Seeds.swap_first h47) (Seeds.swap_first h126) (Seeds.swap_last h141))

theorem t2070 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h42 : W42 m) (h79 : W79 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit59 (r1076 m) (Seeds.swap_last h79) h121 (Seeds.swap_first h143) (Seeds.swap_last (Seeds.swap_first h0)) h160)
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.unit61 (r648 m) h16 h7 h42 h143 (Seeds.swap_last h124))
    (fun h125 => ctx.cL74 (r3048 m) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_first h125) h143 (Seeds.swap_last (Seeds.swap_first h0)) h126)

theorem t2071 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h79 : W79 m) (h126 : W126 m) (h143 : W143 m) (h160 : W160 m) : False :=
  branch7 m
    (fun h42 => t2070 ctx m h0 h7 h16 h28 h42 h79 h126 h143 h160)
    (fun h43 => Seeds.unit0 (r362 m) h43 h79)
    (fun h44 => ctx.cL128 (r2354 m) (Seeds.swap_last (Seeds.swap_first h33)) h160 (Seeds.swap_last h28) (Seeds.swap_first h44) h7)
    (fun h45 => Seeds.unit0 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h45))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit0 (r3366 m) h47 (Seeds.swap_last h143))

theorem t2072 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h79 : W79 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => Seeds.unit60 (r2780 m) (Seeds.swap_last h0) (Seeds.swap_last h79) (Seeds.swap_last h139))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => t2069 ctx m h0 h7 h16 h28 h33 h79 h98 h126 h141 h160)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => t2071 ctx m h0 h7 h16 h28 h33 h79 h126 h143 h160)

theorem t2073 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) (h180 : W180 m) : False :=
  branch20 m
    (fun h120 => Seeds.unit0 (r902 m) (Seeds.swap_last h120) (Seeds.swap_last h126))
    (fun h121 => Seeds.unit66 (r301 m) (Seeds.swap_first h16) (Seeds.swap_last (Seeds.swap_first h121)) (Seeds.swap_first h180) (Seeds.swap_first h70))
    (fun h122 => Seeds.unit0 (r1080 m) h28 h122)
    (fun h123 => ctx.cL263 (r1598 m) (Seeds.swap_first h126) h123 (Seeds.swap_first h0) (Seeds.swap_first h7) h160)
    (fun h124 => Seeds.six4 (r1250 m) (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_last (Seeds.swap_first h81)) (Seeds.swap_last h139) (Seeds.swap_last h28) (Seeds.swap_first h124))
    (fun h125 => Seeds.unit100 (r3473 m) h180 (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last (Seeds.swap_first h125)) (Seeds.swap_last (Seeds.swap_first h28)) (Seeds.swap_last (Seeds.swap_first h70)))

theorem t2074 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h81 : W81 m) (h126 : W126 m) (h139 : W139 m) (h160 : W160 m) : False :=
  branch30 m
    (fun h180 => t2073 ctx m h0 h7 h16 h28 h70 h81 h126 h139 h160 h180)
    (fun h181 => Seeds.unit60 (r621 m) h28 (Seeds.swap_last h126) (Seeds.swap_last (Seeds.swap_first h181)))
    (fun h182 => Seeds.unit100 (r588 m) (Seeds.swap_first h33) (Seeds.swap_first h182) (Seeds.swap_last h0) h7 (Seeds.swap_first h160))
    (fun h183 => Seeds.unit100 (r1182 m) (Seeds.swap_first h7) (Seeds.swap_first h183) (Seeds.swap_first h0) h33 (Seeds.swap_first h81))
    (fun h184 => Seeds.unit0 (r2672 m) h160 h184)
    (fun h185 => Seeds.six1 (r798 m) (Seeds.swap_last (Seeds.swap_first h185)) h81 h16 h28 (Seeds.swap_last h126) (Seeds.swap_last h139))

theorem t2075 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit0 (r872 m) h126 h138)
    (fun h139 => t2074 ctx m h0 h7 h16 h28 h33 h70 h81 h126 h139 h160)
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1802 m) h81 h141)
    (fun h142 => Seeds.unit60 (r2763 m) h98 h7 (Seeds.swap_first h142))
    (fun h143 => ctx.cL232 (r1224 m) (Seeds.swap_last h16) (Seeds.swap_last h126) (Seeds.swap_first h143) (Seeds.swap_last h33) (Seeds.swap_first h7) (Seeds.swap_last h81))

theorem t2076 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h98 : W98 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => t2072 ctx m h0 h7 h16 h28 h33 h79 h98 h126 h160)
    (fun h80 => Seeds.unit0 (r512 m) h80 h98)
    (fun h81 => t2075 ctx m h0 h7 h16 h28 h33 h70 h81 h98 h126 h160)
    (fun h82 => Seeds.unit100 (r2497 m) (Seeds.swap_last h0) h82 (Seeds.swap_first h33) h160 (Seeds.swap_first h7))
    (fun h83 => Seeds.unit60 (r2790 m) (Seeds.swap_last h28) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2077 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h70 : W70 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch16 m
    (fun h96 => t2065 ctx m h0 h7 h16 h28 h33 h70 h96 h126 h160)
    (fun h97 => t2068 ctx m h0 h7 h16 h28 h33 h70 h97 h126 h160)
    (fun h98 => t2076 ctx m h0 h7 h16 h28 h33 h70 h98 h126 h160)
    (fun h99 => Seeds.unit6 (r1140 m) (Seeds.swap_last h28) (Seeds.swap_last h33) (Seeds.swap_last (Seeds.swap_first h99)))
    (fun h100 => Seeds.unit0 (r2642 m) h100 h160)
    (fun h101 => Seeds.unit60 (r2071 m) (Seeds.swap_last h16) (Seeds.swap_last h28) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t2078 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h33 : W33 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch11 m
    (fun h66 => Seeds.unit6 (r12 m) h0 (Seeds.swap_last h66) (Seeds.swap_last h126))
    (fun h67 => t2054 ctx m h0 h7 h16 h28 h33 h67 h126 h160)
    (fun h68 => Seeds.unit6 (r1206 m) h16 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last (Seeds.swap_first h68)))
    (fun h69 => ctx.cL219 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h28) h160 h7 (Seeds.swap_first h69))
    (fun h70 => t2077 ctx m h0 h7 h16 h28 h33 h70 h126 h160)
    (fun h71 => ctx.cL20 (r722 m) (Seeds.swap_first h0) h16 h71)

theorem t2079 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h126 : W126 m) (h160 : W160 m) : False :=
  branch5 m
    (fun h30 => Seeds.unit0 (r12 m) h0 (Seeds.swap_last h30))
    (fun h31 => t2033 ctx m h0 h7 h16 h28 h31 h126 h160)
    (fun h32 => t2048 ctx m h0 h7 h16 h28 h32 h126 h160)
    (fun h33 => t2078 ctx m h0 h7 h16 h28 h33 h126 h160)
    (fun h34 => Seeds.unit0 (r1230 m) (Seeds.swap_last h16) (Seeds.swap_last h34))
    (fun h35 => Seeds.unit0 (r2652 m) h35 (Seeds.swap_last h160))

theorem L103 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h28 : W28 m) (h126 : W126 m) (h160 : W160 m) : False :=
  t2079 ctx m h0 h7 h16 h28 h126 h160

theorem t2080 (_ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h45 : W45 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch23 m
    (fun h138 => Seeds.unit100 (r1555 m) (Seeds.swap_last (Seeds.swap_first h16)) (Seeds.swap_last h97) (Seeds.swap_last (Seeds.swap_first h138)) h124 h32)
    (fun h139 => Seeds.five40 (r518 m) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h32) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => Seeds.unit83 (r1438 m) (Seeds.swap_first h124) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_last h45) h16 (Seeds.swap_first h143) h7)

theorem t2081 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h97 : W97 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit0 (r368 m) h43 h97)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => t2080 ctx m h7 h16 h32 h45 h65 h67 h97 h124)
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))

theorem t2082 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h81 : W81 m) (h101 : W101 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit66 (r1249 m) h7 (Seeds.swap_first h182) (Seeds.swap_last (Seeds.swap_first h101)) h43)
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))

theorem t2083 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h124 : W124 m) (h182 : W182 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit6 (r2534 m) h65 (Seeds.swap_last (Seeds.swap_first h67)) (Seeds.swap_last (Seeds.swap_first h79)))
    (fun h80 => ctx.cL165 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_first h124) (Seeds.swap_first h67) (Seeds.swap_last h80))
    (fun h81 => t2082 ctx m h7 h16 h27 h32 h65 h67 h81 h101 h124 h182)
    (fun h82 => Seeds.unit0 (r1928 m) h82 h182)
    (fun h83 => Seeds.five3 (r1830 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last h83) (Seeds.swap_last h16) (Seeds.swap_last h27))

theorem t2084 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => Seeds.unit61 (r2154 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) h124 (Seeds.swap_last h27) (Seeds.swap_last h42))
    (fun h43 => Seeds.unit100 (r2273 m) (Seeds.swap_last h101) (Seeds.swap_last h7) (Seeds.swap_last h184) (Seeds.swap_last (Seeds.swap_first h129)) (Seeds.swap_last h43))
    (fun h44 => Seeds.unit0 (r540 m) (Seeds.swap_last h32) (Seeds.swap_last h44))
    (fun h45 => ctx.cL286 (r1832 m) h124 (Seeds.swap_first h138) (Seeds.swap_last (Seeds.swap_first h7)) h184 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last h101))
    (fun h46 => Seeds.unit0 (r1236 m) (Seeds.swap_last h16) (Seeds.swap_last h46))
    (fun h47 => Seeds.unit66 (r999 m) (Seeds.swap_last (Seeds.swap_first h47)) (Seeds.swap_last h65) (Seeds.swap_first h67) (Seeds.swap_first h32))

theorem t2085 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h124 : W124 m) (h129 : W129 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t2084 ctx m h7 h16 h27 h32 h65 h67 h101 h124 h129 h138 h184)
    (fun h139 => Seeds.five40 (r518 m) (Seeds.swap_last h67) (Seeds.swap_first h16) (Seeds.swap_last h32) (Seeds.swap_first h65) (Seeds.swap_last (Seeds.swap_first h139)))
    (fun h140 => Seeds.unit0 (r1212 m) h16 (Seeds.swap_last h140))
    (fun h141 => Seeds.unit0 (r1862 m) (Seeds.swap_last h124) (Seeds.swap_last h141))
    (fun h142 => Seeds.unit60 (r2773 m) (Seeds.swap_last h32) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h142)))
    (fun h143 => ctx.cL143 (r2288 m) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_first h129) h7 h143)

theorem t2086 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL70 (r1598 m) (Seeds.swap_first h126) h124 (Seeds.swap_first h7) (Seeds.swap_first h67) (Seeds.swap_last h27))
    (fun h127 => Seeds.unit6 (r36 m) (Seeds.swap_last h0) (Seeds.swap_last h67) (Seeds.swap_last h127))
    (fun h128 => Seeds.unit0 (r1206 m) h16 (Seeds.swap_last h128))
    (fun h129 => t2085 ctx m h7 h16 h27 h32 h65 h67 h101 h124 h129 h184)
    (fun h130 => Seeds.unit60 (r3492 m) (Seeds.swap_last h7) (Seeds.swap_last h32) (Seeds.swap_last h130))
    (fun h131 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))

theorem t2087 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit107 (r2090 m) (Seeds.swap_first h27) (Seeds.swap_last h32) (Seeds.swap_last (Seeds.swap_first h7)) h180 (Seeds.swap_last h16))
    (fun h181 => Seeds.unit0 (r1838 m) h124 (Seeds.swap_last h181))
    (fun h182 => t2083 ctx m h0 h7 h16 h27 h32 h65 h67 h101 h124 h182)
    (fun h183 => Seeds.unit0 (r2534 m) h65 (Seeds.swap_last h183))
    (fun h184 => t2086 ctx m h0 h7 h16 h27 h32 h65 h67 h101 h124 h184)
    (fun h185 => Seeds.unit0 (r3368 m) h101 h185)

theorem t2088 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h65 : W65 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => Seeds.unit0 (r272 m) h67 h96)
    (fun h97 => t2081 ctx m h7 h16 h27 h32 h65 h67 h97 h124)
    (fun h98 => Seeds.unit0 (r494 m) h32 (Seeds.swap_last h98))
    (fun h99 => Seeds.unit0 (r2580 m) (Seeds.swap_last h65) (Seeds.swap_last h99))
    (fun h100 => Seeds.unit60 (r2077 m) (Seeds.swap_last h16) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h100)))
    (fun h101 => t2087 ctx m h0 h7 h16 h27 h32 h65 h67 h101 h124)

theorem t2089 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h27 : W27 m) (h32 : W32 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r302 m) (Seeds.swap_last h61) (Seeds.swap_last h67))
    (fun h62 => ctx.cL20 (r3174 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_first h62) (Seeds.swap_first h0))
    (fun h63 => Seeds.unit52 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) h7 (Seeds.swap_first h63))
    (fun h64 => Seeds.unit0 (r1800 m) h64 h124)
    (fun h65 => t2088 ctx m h0 h7 h16 h27 h32 h65 h67 h124)

theorem t2090 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h67 : W67 m) (h124 : W124 m) : False :=
  branch4 m
    (fun h24 => Seeds.unit0 (r6 m) h0 (Seeds.swap_last h24))
    (fun h25 => ctx.cL20 (r1830 m) h124 (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last (Seeds.swap_first h25)))
    (fun h26 => ctx.cL20 (r24 m) (Seeds.swap_last h0) h26 h124)
    (fun h27 => t2089 ctx m h0 h7 h16 h27 h32 h67 h124)
    (fun h28 => ctx.cL197 m h0 h7 h16 h28 h67 h124)
    (fun h29 => ctx.cL243 (r528 m) (Seeds.swap_last h32) (Seeds.swap_last h67) (Seeds.swap_first h16) h29 (Seeds.swap_last h124))

theorem L134 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h32 : W32 m) (h67 : W67 m) (h124 : W124 m) : False :=
  t2090 ctx m h0 h7 h16 h32 h67 h124

theorem t2091 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h33 : W33 m) (h45 : W45 m) (h62 : W62 m) (h99 : W99 m) (h131 : W131 m) (h181 : W181 m) : False :=
  branch13 m
    (fun h78 => Seeds.unit0 (r134 m) h7 (Seeds.swap_last h78))
    (fun h79 => Seeds.unit0 (r422 m) (Seeds.swap_last h62) (Seeds.swap_last h79))
    (fun h80 => ctx.cL203 (r390 m) h62 (Seeds.swap_last h7) (Seeds.swap_last h80) (Seeds.swap_first h99) (Seeds.swap_first h45) (Seeds.swap_first h181))
    (fun h81 => ctx.cL20 (r1202 m) h16 (Seeds.swap_last h45) (Seeds.swap_last h81))
    (fun h82 => ctx.cL119 (r972 m) h33 (Seeds.swap_last (Seeds.swap_first h0)) h131 h45 (Seeds.swap_first h82))
    (fun h83 => Seeds.unit6 (r1158 m) (Seeds.swap_last h45) (Seeds.swap_last h16) (Seeds.swap_last h83))

theorem t2092 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h131 : W131 m) (h181 : W181 m) : False :=
  branch10 m
    (fun h60 => Seeds.unit0 (r120 m) h7 h60)
    (fun h61 => Seeds.unit0 (r240 m) h25 h61)
    (fun h62 => t2091 ctx m h0 h7 h16 h33 h45 h62 h99 h131 h181)
    (fun h63 => Seeds.unit6 (r1680 m) h63 (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h64 => Seeds.unit0 (r1814 m) h64 (Seeds.swap_last h181))
    (fun h65 => Seeds.unit60 (r2107 m) (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))

theorem t2093 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h99 : W99 m) (h131 : W131 m) : False :=
  branch30 m
    (fun h180 => Seeds.unit60 (r4259 m) (Seeds.swap_last h180) (Seeds.swap_first h7) (Seeds.swap_first h25))
    (fun h181 => t2092 ctx m h0 h7 h16 h25 h33 h45 h99 h131 h181)
    (fun h182 => Seeds.five35 (r1812 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h182) h0 (Seeds.swap_last (Seeds.swap_first h131)) h33)
    (fun h183 => Seeds.unit60 (r2093 m) h183 (Seeds.swap_first h33) (Seeds.swap_first h45))
    (fun h184 => Seeds.unit0 (r2678 m) h131 (Seeds.swap_last h184))
    (fun h185 => Seeds.unit100 (r3099 m) (Seeds.swap_last h25) h16 (Seeds.swap_first h99) (Seeds.swap_last h185) (Seeds.swap_last (Seeds.swap_first h0)))

theorem t2094 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h16 : W16 m) (h25 : W25 m) (h33 : W33 m) (h45 : W45 m) (h131 : W131 m) : False :=
  branch16 m
    (fun h96 => ctx.cL6 (r2244 m) (Seeds.swap_last (Seeds.swap_first h96)) (Seeds.swap_first h33) (Seeds.swap_first h45) (Seeds.swap_last h7))
    (fun h97 => ctx.cL20 (r2964 m) (Seeds.swap_last (Seeds.swap_first h97)) (Seeds.swap_first h45) (Seeds.swap_first h33))
    (fun h98 => ctx.cL115 (r2168 m) (Seeds.swap_first h25) (Seeds.swap_first h33) h98 h45 h7)
    (fun h99 => t2093 ctx m h0 h7 h16 h25 h33 h45 h99 h131)
    (fun h100 => ctx.cL20 (r2652 m) h100 (Seeds.swap_last (Seeds.swap_first h33)) (Seeds.swap_last (Seeds.swap_first h45)))
    (fun h101 => ctx.cL20 (r3372 m) h101 (Seeds.swap_last (Seeds.swap_first h45)) (Seeds.swap_last (Seeds.swap_first h33)))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨L103 ctx, L134 ctx, t2094 ctx⟩

end SevenDirections.Checked.B25
