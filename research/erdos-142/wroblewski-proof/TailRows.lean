import SphereRows0
import SphereRows1
import SphereRows2
import SphereRows3
import SphereRows4
import SphereRows5
import SphereRows6

namespace Erdos142Nroot

/-- Overlapping verified full and translated mixed-radix spheres cover the seed interval. -/
theorem seed_range (n : ℕ) (lo : 7000001≤n) (hi : n≤2409308504186880) : RootBound n := by
  by_cases h0 : n ≤ 7151616
  · exact root_of_row (a:=6787820) seedRow00 (by decide) (le_trans (by decide : 6787820 ≤ 7000001) lo) h0
  by_cases h1 : n ≤ 7254528
  · exact root_of_row (a:=7151617) seedRow01 (by decide) (le_trans (by decide : 7151617 ≤ 7151616+1) (Nat.lt_of_not_ge h0)) h1
  by_cases h2 : n ≤ 7888896
  · exact root_of_row (a:=7175645) seedRow02 (by decide) (le_trans (by decide : 7175645 ≤ 7254528+1) (Nat.lt_of_not_ge h1)) h2
  by_cases h3 : n ≤ 8071936
  · exact root_of_row (a:=7888897) seedRow03 (by decide) (le_trans (by decide : 7888897 ≤ 7888896+1) (Nat.lt_of_not_ge h2)) h3
  by_cases h4 : n ≤ 8146944
  · exact root_of_row (a:=7997330) seedRow04 (by decide) (le_trans (by decide : 7997330 ≤ 8071936+1) (Nat.lt_of_not_ge h3)) h4
  by_cases h5 : n ≤ 8354304
  · exact root_of_row (a:=8146945) seedRow05 (by decide) (le_trans (by decide : 8146945 ≤ 8146944+1) (Nat.lt_of_not_ge h4)) h5
  by_cases h6 : n ≤ 8755200
  · exact root_of_row (a:=8346980) seedRow06 (by decide) (le_trans (by decide : 8346980 ≤ 8354304+1) (Nat.lt_of_not_ge h5)) h6
  by_cases h7 : n ≤ 9125888
  · exact root_of_row (a:=8400449) seedRow07 (by decide) (le_trans (by decide : 8400449 ≤ 8755200+1) (Nat.lt_of_not_ge h6)) h7
  by_cases h8 : n ≤ 9406720
  · exact root_of_row (a:=9125889) seedRow08 (by decide) (le_trans (by decide : 9125889 ≤ 9125888+1) (Nat.lt_of_not_ge h7)) h8
  by_cases h9 : n ≤ 9449472
  · exact root_of_row (a:=9362386) seedRow09 (by decide) (le_trans (by decide : 9362386 ≤ 9406720+1) (Nat.lt_of_not_ge h8)) h9
  by_cases h10 : n ≤ 9755136
  · exact root_of_row (a:=9449473) seedRow10 (by decide) (le_trans (by decide : 9449473 ≤ 9449472+1) (Nat.lt_of_not_ge h9)) h10
  by_cases h11 : n ≤ 9860608
  · exact root_of_row (a:=9755137) seedRow11 (by decide) (le_trans (by decide : 9755137 ≤ 9755136+1) (Nat.lt_of_not_ge h10)) h11
  by_cases h12 : n ≤ 10468864
  · exact root_of_row (a:=9834313) seedRow12 (by decide) (le_trans (by decide : 9834313 ≤ 9860608+1) (Nat.lt_of_not_ge h11)) h12
  by_cases h13 : n ≤ 10779648
  · exact root_of_row (a:=10264278) seedRow13 (by decide) (le_trans (by decide : 10264278 ≤ 10468864+1) (Nat.lt_of_not_ge h12)) h13
  by_cases h14 : n ≤ 11135360
  · exact root_of_row (a:=10779649) seedRow14 (by decide) (le_trans (by decide : 10779649 ≤ 10779648+1) (Nat.lt_of_not_ge h13)) h14
  by_cases h15 : n ≤ 11200512
  · exact root_of_row (a:=10960443) seedRow15 (by decide) (le_trans (by decide : 10960443 ≤ 11135360+1) (Nat.lt_of_not_ge h14)) h15
  by_cases h16 : n ≤ 11546624
  · exact root_of_row (a:=11056146) seedRow16 (by decide) (le_trans (by decide : 11056146 ≤ 11200512+1) (Nat.lt_of_not_ge h15)) h16
  by_cases h17 : n ≤ 12418560
  · exact root_of_row (a:=11512923) seedRow17 (by decide) (le_trans (by decide : 11512923 ≤ 11546624+1) (Nat.lt_of_not_ge h16)) h17
  by_cases h18 : n ≤ 12627968
  · exact root_of_row (a:=12418561) seedRow18 (by decide) (le_trans (by decide : 12418561 ≤ 12418560+1) (Nat.lt_of_not_ge h17)) h18
  by_cases h19 : n ≤ 13541376
  · exact root_of_row (a:=12621979) seedRow19 (by decide) (le_trans (by decide : 12621979 ≤ 12627968+1) (Nat.lt_of_not_ge h18)) h19
  by_cases h20 : n ≤ 14457856
  · exact root_of_row (a:=13478053) seedRow20 (by decide) (le_trans (by decide : 13478053 ≤ 13541376+1) (Nat.lt_of_not_ge h19)) h20
  by_cases h21 : n ≤ 14561792
  · exact root_of_row (a:=14300583) seedRow21 (by decide) (le_trans (by decide : 14300583 ≤ 14457856+1) (Nat.lt_of_not_ge h20)) h21
  by_cases h22 : n ≤ 14611968
  · exact root_of_row (a:=14561793) seedRow22 (by decide) (le_trans (by decide : 14561793 ≤ 14561792+1) (Nat.lt_of_not_ge h21)) h22
  by_cases h23 : n ≤ 14625792
  · exact root_of_row (a:=14574237) seedRow23 (by decide) (le_trans (by decide : 14574237 ≤ 14611968+1) (Nat.lt_of_not_ge h22)) h23
  by_cases h24 : n ≤ 14801920
  · exact root_of_row (a:=14625793) seedRow24 (by decide) (le_trans (by decide : 14625793 ≤ 14625792+1) (Nat.lt_of_not_ge h23)) h24
  by_cases h25 : n ≤ 14894080
  · exact root_of_row (a:=14776413) seedRow25 (by decide) (le_trans (by decide : 14776413 ≤ 14801920+1) (Nat.lt_of_not_ge h24)) h25
  by_cases h26 : n ≤ 15037952
  · exact root_of_row (a:=14894081) seedRow26 (by decide) (le_trans (by decide : 14894081 ≤ 14894080+1) (Nat.lt_of_not_ge h25)) h26
  by_cases h27 : n ≤ 15777792
  · exact root_of_row (a:=14925942) seedRow27 (by decide) (le_trans (by decide : 14925942 ≤ 15037952+1) (Nat.lt_of_not_ge h26)) h27
  by_cases h28 : n ≤ 16998400
  · exact root_of_row (a:=15521243) seedRow28 (by decide) (le_trans (by decide : 15521243 ≤ 15777792+1) (Nat.lt_of_not_ge h27)) h28
  by_cases h29 : n ≤ 17368064
  · exact root_of_row (a:=15778609) seedRow29 (by decide) (le_trans (by decide : 15778609 ≤ 16998400+1) (Nat.lt_of_not_ge h28)) h29
  by_cases h30 : n ≤ 18780160
  · exact root_of_row (a:=17364469) seedRow30 (by decide) (le_trans (by decide : 17364469 ≤ 17368064+1) (Nat.lt_of_not_ge h29)) h30
  by_cases h31 : n ≤ 20594176
  · exact root_of_row (a:=18471845) seedRow31 (by decide) (le_trans (by decide : 18471845 ≤ 18780160+1) (Nat.lt_of_not_ge h30)) h31
  by_cases h32 : n ≤ 23623680
  · exact root_of_row (a:=20199003) seedRow32 (by decide) (le_trans (by decide : 20199003 ≤ 20594176+1) (Nat.lt_of_not_ge h31)) h32
  by_cases h33 : n ≤ 27611136
  · exact root_of_row (a:=23470622) seedRow33 (by decide) (le_trans (by decide : 23470622 ≤ 23623680+1) (Nat.lt_of_not_ge h32)) h33
  by_cases h34 : n ≤ 34174976
  · exact root_of_row (a:=27301910) seedRow34 (by decide) (le_trans (by decide : 27301910 ≤ 27611136+1) (Nat.lt_of_not_ge h33)) h34
  by_cases h35 : n ≤ 41322496
  · exact root_of_row (a:=33573149) seedRow35 (by decide) (le_trans (by decide : 33573149 ≤ 34174976+1) (Nat.lt_of_not_ge h34)) h35
  by_cases h36 : n ≤ 50509824
  · exact root_of_row (a:=41284890) seedRow36 (by decide) (le_trans (by decide : 41284890 ≤ 41322496+1) (Nat.lt_of_not_ge h35)) h36
  by_cases h37 : n ≤ 62216192
  · exact root_of_row (a:=48641371) seedRow37 (by decide) (le_trans (by decide : 48641371 ≤ 50509824+1) (Nat.lt_of_not_ge h36)) h37
  by_cases h38 : n ≤ 80153600
  · exact root_of_row (a:=59814277) seedRow38 (by decide) (le_trans (by decide : 59814277 ≤ 62216192+1) (Nat.lt_of_not_ge h37)) h38
  by_cases h39 : n ≤ 103578624
  · exact root_of_row (a:=79535785) seedRow39 (by decide) (le_trans (by decide : 79535785 ≤ 80153600+1) (Nat.lt_of_not_ge h38)) h39
  by_cases h40 : n ≤ 137035264
  · exact root_of_row (a:=101674513) seedRow40 (by decide) (le_trans (by decide : 101674513 ≤ 103578624+1) (Nat.lt_of_not_ge h39)) h40
  by_cases h41 : n ≤ 197345280
  · exact root_of_row (a:=135037634) seedRow41 (by decide) (le_trans (by decide : 135037634 ≤ 137035264+1) (Nat.lt_of_not_ge h40)) h41
  by_cases h42 : n ≤ 297328640
  · exact root_of_row (a:=197082480) seedRow42 (by decide) (le_trans (by decide : 197082480 ≤ 197345280+1) (Nat.lt_of_not_ge h41)) h42
  by_cases h43 : n ≤ 475443200
  · exact root_of_row (a:=295846641) seedRow43 (by decide) (le_trans (by decide : 295846641 ≤ 297328640+1) (Nat.lt_of_not_ge h42)) h43
  by_cases h44 : n ≤ 796841984
  · exact root_of_row (a:=474669500) seedRow44 (by decide) (le_trans (by decide : 474669500 ≤ 475443200+1) (Nat.lt_of_not_ge h43)) h44
  by_cases h45 : n ≤ 1465600000
  · exact root_of_row (a:=754221503) seedRow45 (by decide) (le_trans (by decide : 754221503 ≤ 796841984+1) (Nat.lt_of_not_ge h44)) h45
  by_cases h46 : n ≤ 3059261440
  · exact root_of_row (a:=1457855027) seedRow46 (by decide) (le_trans (by decide : 1457855027 ≤ 1465600000+1) (Nat.lt_of_not_ge h45)) h46
  by_cases h47 : n ≤ 6903382016
  · exact root_of_row (a:=3037287302) seedRow47 (by decide) (le_trans (by decide : 3037287302 ≤ 3059261440+1) (Nat.lt_of_not_ge h46)) h47
  by_cases h48 : n ≤ 18778697728
  · exact root_of_row (a:=6787993521) seedRow48 (by decide) (le_trans (by decide : 6787993521 ≤ 6903382016+1) (Nat.lt_of_not_ge h47)) h48
  by_cases h49 : n ≤ 58587359232
  · exact root_of_row (a:=17764663603) seedRow49 (by decide) (le_trans (by decide : 17764663603 ≤ 18778697728+1) (Nat.lt_of_not_ge h48)) h49
  by_cases h50 : n ≤ 221387792384
  · exact root_of_row (a:=54445972276) seedRow50 (by decide) (le_trans (by decide : 54445972276 ≤ 58587359232+1) (Nat.lt_of_not_ge h49)) h50
  by_cases h51 : n ≤ 1154548916224
  · exact root_of_row (a:=219682917349) seedRow51 (by decide) (le_trans (by decide : 219682917349 ≤ 221387792384+1) (Nat.lt_of_not_ge h50)) h51
  by_cases h52 : n ≤ 8118727458816
  · exact root_of_row (a:=1112871421772) seedRow52 (by decide) (le_trans (by decide : 1112871421772 ≤ 1154548916224+1) (Nat.lt_of_not_ge h51)) h52
  by_cases h53 : n ≤ 84573007167488
  · exact root_of_row (a:=7945767465233) seedRow53 (by decide) (le_trans (by decide : 7945767465233 ≤ 8118727458816+1) (Nat.lt_of_not_ge h52)) h53
  by_cases h54 : n ≤ 1461917158776832
  · exact root_of_row (a:=79341697249196) seedRow54 (by decide) (le_trans (by decide : 79341697249196 ≤ 84573007167488+1) (Nat.lt_of_not_ge h53)) h54
  exact root_of_row (a:=1363267491669760) seedRow55 (by decide) (le_trans (by decide : 1363267491669760 ≤ 1461917158776832+1) (Nat.lt_of_not_ge h54)) (hi.trans (by decide))

theorem sphere_tail (n : ℕ) (hn : 7000001≤n) : RootBound n :=
  all_large_of_seed sphere_digits seed_range n hn

end Erdos142Nroot
#print axioms Erdos142Nroot.sphere_tail
