import SevenMixedTable25M16
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_17 : Floor4 α 0 0 0 17 360 :=
  floor4_step 0 0 0 17 360 0 0 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_16) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_16 : Floor4 α 0 0 1 16 254 :=
  floor4_step 0 0 1 16 254 0 0 254 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_16) (fun _ => v0_0_1_15) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_15 : Floor4 α 0 0 2 15 204 :=
  floor4_step 0 0 2 15 204 0 0 174 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_15) (fun _ => v0_0_2_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_14 : Floor4 α 0 0 3 14 180 :=
  floor4_step 0 0 3 14 180 0 0 140 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_14) (fun _ => v0_0_3_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_13 : Floor4 α 0 0 4 13 167 :=
  floor4_step 0 0 4 13 167 0 0 124 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_13) (fun _ => v0_0_4_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_12 : Floor4 α 0 0 5 12 160 :=
  floor4_step 0 0 5 12 160 0 0 116 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_12) (fun _ => v0_0_5_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_11 : Floor4 α 0 0 6 11 156 :=
  floor4_step 0 0 6 11 156 0 0 111 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_11) (fun _ => v0_0_6_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_10 : Floor4 α 0 0 7 10 154 :=
  floor4_step 0 0 7 10 154 0 0 109 108 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_10) (fun _ => v0_0_7_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_9 : Floor4 α 0 0 8 9 153 :=
  floor4_step 0 0 8 9 153 0 0 108 108 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_9) (fun _ => v0_0_8_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_8 : Floor4 α 0 0 9 8 153 :=
  floor4_step 0 0 9 8 153 0 0 108 108 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_8) (fun _ => v0_0_9_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_7 : Floor4 α 0 0 10 7 154 :=
  floor4_step 0 0 10 7 154 0 0 108 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_7) (fun _ => v0_0_10_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_6 : Floor4 α 0 0 11 6 156 :=
  floor4_step 0 0 11 6 156 0 0 109 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_6) (fun _ => v0_0_11_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_5 : Floor4 α 0 0 12 5 160 :=
  floor4_step 0 0 12 5 160 0 0 111 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_5) (fun _ => v0_0_12_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_4 : Floor4 α 0 0 13 4 167 :=
  floor4_step 0 0 13 4 167 0 0 116 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_4) (fun _ => v0_0_13_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_3 : Floor4 α 0 0 14 3 180 :=
  floor4_step 0 0 14 3 180 0 0 124 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_3) (fun _ => v0_0_14_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_2 : Floor4 α 0 0 15 2 204 :=
  floor4_step 0 0 15 2 204 0 0 140 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_2) (fun _ => v0_0_15_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_16_1 : Floor4 α 0 0 16 1 254 :=
  floor4_step 0 0 16 1 254 0 0 174 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_15_1) (fun _ => v0_0_16_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_17_0 : Floor4 α 0 0 17 0 360 :=
  floor4_step 0 0 17 0 360 0 0 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_16_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_16 : Floor4 α 0 1 0 16 360 :=
  floor4_step 0 1 0 16 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_16) (fun _ => floor_zero _) (fun _ => v0_1_0_15) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_15 : Floor4 α 0 1 1 15 254 :=
  floor4_step 0 1 1 15 254 0 174 254 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_15) (fun _ => v0_1_0_15) (fun _ => v0_1_1_14) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_14 : Floor4 α 0 1 2 14 204 :=
  floor4_step 0 1 2 14 204 0 140 174 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_14) (fun _ => v0_1_1_14) (fun _ => v0_1_2_13) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_13 : Floor4 α 0 1 3 13 180 :=
  floor4_step 0 1 3 13 180 0 124 140 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_13) (fun _ => v0_1_2_13) (fun _ => v0_1_3_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_12 : Floor4 α 0 1 4 12 167 :=
  floor4_step 0 1 4 12 167 0 116 124 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_12) (fun _ => v0_1_3_12) (fun _ => v0_1_4_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_11 : Floor4 α 0 1 5 11 160 :=
  floor4_step 0 1 5 11 160 0 111 116 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_11) (fun _ => v0_1_4_11) (fun _ => v0_1_5_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_10 : Floor4 α 0 1 6 10 156 :=
  floor4_step 0 1 6 10 156 0 109 111 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_10) (fun _ => v0_1_5_10) (fun _ => v0_1_6_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_9 : Floor4 α 0 1 7 9 154 :=
  floor4_step 0 1 7 9 154 0 108 109 108 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_9) (fun _ => v0_1_6_9) (fun _ => v0_1_7_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_8 : Floor4 α 0 1 8 8 153 :=
  floor4_step 0 1 8 8 153 0 108 108 108 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_8) (fun _ => v0_1_7_8) (fun _ => v0_1_8_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_7 : Floor4 α 0 1 9 7 154 :=
  floor4_step 0 1 9 7 154 0 108 108 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_7) (fun _ => v0_1_8_7) (fun _ => v0_1_9_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_6 : Floor4 α 0 1 10 6 156 :=
  floor4_step 0 1 10 6 156 0 109 109 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_6) (fun _ => v0_1_9_6) (fun _ => v0_1_10_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_5 : Floor4 α 0 1 11 5 160 :=
  floor4_step 0 1 11 5 160 0 111 111 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_5) (fun _ => v0_1_10_5) (fun _ => v0_1_11_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_4 : Floor4 α 0 1 12 4 167 :=
  floor4_step 0 1 12 4 167 0 116 116 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_4) (fun _ => v0_1_11_4) (fun _ => v0_1_12_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_3 : Floor4 α 0 1 13 3 180 :=
  floor4_step 0 1 13 3 180 0 124 124 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_3) (fun _ => v0_1_12_3) (fun _ => v0_1_13_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_14_2 : Floor4 α 0 1 14 2 204 :=
  floor4_step 0 1 14 2 204 0 140 140 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_14_2) (fun _ => v0_1_13_2) (fun _ => v0_1_14_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_15_1 : Floor4 α 0 1 15 1 254 :=
  floor4_step 0 1 15 1 254 0 174 174 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_15_1) (fun _ => v0_1_14_1) (fun _ => v0_1_15_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_16_0 : Floor4 α 0 1 16 0 360 :=
  floor4_step 0 1 16 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_16_0) (fun _ => v0_1_15_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_15 : Floor4 α 0 2 0 15 360 :=
  floor4_step 0 2 0 15 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_15) (fun _ => floor_zero _) (fun _ => v0_2_0_14) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_14 : Floor4 α 0 2 1 14 254 :=
  floor4_step 0 2 1 14 254 0 174 254 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_14) (fun _ => v0_2_0_14) (fun _ => v0_2_1_13) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_13 : Floor4 α 0 2 2 13 204 :=
  floor4_step 0 2 2 13 204 0 140 174 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_13) (fun _ => v0_2_1_13) (fun _ => v0_2_2_12) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_12 : Floor4 α 0 2 3 12 180 :=
  floor4_step 0 2 3 12 180 0 124 140 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_12) (fun _ => v0_2_2_12) (fun _ => v0_2_3_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_11 : Floor4 α 0 2 4 11 167 :=
  floor4_step 0 2 4 11 167 0 116 124 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_11) (fun _ => v0_2_3_11) (fun _ => v0_2_4_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_10 : Floor4 α 0 2 5 10 160 :=
  floor4_step 0 2 5 10 160 0 111 116 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_10) (fun _ => v0_2_4_10) (fun _ => v0_2_5_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_9 : Floor4 α 0 2 6 9 156 :=
  floor4_step 0 2 6 9 156 0 109 111 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_9) (fun _ => v0_2_5_9) (fun _ => v0_2_6_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_8 : Floor4 α 0 2 7 8 154 :=
  floor4_step 0 2 7 8 154 0 108 109 108 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_8) (fun _ => v0_2_6_8) (fun _ => v0_2_7_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_7 : Floor4 α 0 2 8 7 154 :=
  floor4_step 0 2 8 7 154 0 108 108 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_7) (fun _ => v0_2_7_7) (fun _ => v0_2_8_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_6 : Floor4 α 0 2 9 6 156 :=
  floor4_step 0 2 9 6 156 0 109 109 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_6) (fun _ => v0_2_8_6) (fun _ => v0_2_9_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_5 : Floor4 α 0 2 10 5 160 :=
  floor4_step 0 2 10 5 160 0 111 111 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_5) (fun _ => v0_2_9_5) (fun _ => v0_2_10_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_4 : Floor4 α 0 2 11 4 167 :=
  floor4_step 0 2 11 4 167 0 116 116 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_4) (fun _ => v0_2_10_4) (fun _ => v0_2_11_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_3 : Floor4 α 0 2 12 3 180 :=
  floor4_step 0 2 12 3 180 0 124 124 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_3) (fun _ => v0_2_11_3) (fun _ => v0_2_12_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_13_2 : Floor4 α 0 2 13 2 204 :=
  floor4_step 0 2 13 2 204 0 140 140 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_13_2) (fun _ => v0_2_12_2) (fun _ => v0_2_13_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_14_1 : Floor4 α 0 2 14 1 254 :=
  floor4_step 0 2 14 1 254 0 174 174 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_14_1) (fun _ => v0_2_13_1) (fun _ => v0_2_14_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_15_0 : Floor4 α 0 2 15 0 360 :=
  floor4_step 0 2 15 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_15_0) (fun _ => v0_2_14_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_14 : Floor4 α 0 3 0 14 360 :=
  floor4_step 0 3 0 14 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_14) (fun _ => floor_zero _) (fun _ => v0_3_0_13) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_13 : Floor4 α 0 3 1 13 254 :=
  floor4_step 0 3 1 13 254 0 174 254 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_13) (fun _ => v0_3_0_13) (fun _ => v0_3_1_12) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_12 : Floor4 α 0 3 2 12 204 :=
  floor4_step 0 3 2 12 204 0 140 174 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_12) (fun _ => v0_3_1_12) (fun _ => v0_3_2_11) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_11 : Floor4 α 0 3 3 11 180 :=
  floor4_step 0 3 3 11 180 0 124 140 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_11) (fun _ => v0_3_2_11) (fun _ => v0_3_3_10) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_10 : Floor4 α 0 3 4 10 167 :=
  floor4_step 0 3 4 10 167 0 116 124 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_10) (fun _ => v0_3_3_10) (fun _ => v0_3_4_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_9 : Floor4 α 0 3 5 9 160 :=
  floor4_step 0 3 5 9 160 0 111 116 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_9) (fun _ => v0_3_4_9) (fun _ => v0_3_5_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_8 : Floor4 α 0 3 6 8 156 :=
  floor4_step 0 3 6 8 156 0 109 111 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_8) (fun _ => v0_3_5_8) (fun _ => v0_3_6_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_7 : Floor4 α 0 3 7 7 155 :=
  floor4_step 0 3 7 7 155 0 108 109 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_7) (fun _ => v0_3_6_7) (fun _ => v0_3_7_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_6 : Floor4 α 0 3 8 6 156 :=
  floor4_step 0 3 8 6 156 0 109 109 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_6) (fun _ => v0_3_7_6) (fun _ => v0_3_8_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_5 : Floor4 α 0 3 9 5 160 :=
  floor4_step 0 3 9 5 160 0 111 111 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_5) (fun _ => v0_3_8_5) (fun _ => v0_3_9_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_4 : Floor4 α 0 3 10 4 167 :=
  floor4_step 0 3 10 4 167 0 116 116 124 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_4) (fun _ => v0_3_9_4) (fun _ => v0_3_10_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_11_3 : Floor4 α 0 3 11 3 180 :=
  floor4_step 0 3 11 3 180 0 124 124 140 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_11_3) (fun _ => v0_3_10_3) (fun _ => v0_3_11_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_12_2 : Floor4 α 0 3 12 2 204 :=
  floor4_step 0 3 12 2 204 0 140 140 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_12_2) (fun _ => v0_3_11_2) (fun _ => v0_3_12_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_13_1 : Floor4 α 0 3 13 1 254 :=
  floor4_step 0 3 13 1 254 0 174 174 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_13_1) (fun _ => v0_3_12_1) (fun _ => v0_3_13_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_14_0 : Floor4 α 0 3 14 0 360 :=
  floor4_step 0 3 14 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_14_0) (fun _ => v0_3_13_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_13 : Floor4 α 0 4 0 13 360 :=
  floor4_step 0 4 0 13 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_13) (fun _ => floor_zero _) (fun _ => v0_4_0_12) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_12 : Floor4 α 0 4 1 12 255 :=
  floor4_step 0 4 1 12 255 0 174 254 175 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_12) (fun _ => v0_4_0_12) (fun _ => v0_4_1_11) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_11 : Floor4 α 0 4 2 11 206 :=
  floor4_step 0 4 2 11 206 0 140 175 142 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_11) (fun _ => v0_4_1_11) (fun _ => v0_4_2_10) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_10 : Floor4 α 0 4 3 10 183 :=
  floor4_step 0 4 3 10 183 0 124 142 127 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_10) (fun _ => v0_4_2_10) (fun _ => v0_4_3_9) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_9 : Floor4 α 0 4 4 9 171 :=
  floor4_step 0 4 4 9 171 0 116 127 120 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_9) (fun _ => v0_4_3_9) (fun _ => v0_4_4_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_8 : Floor4 α 0 4 5 8 165 :=
  floor4_step 0 4 5 8 165 0 111 120 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_8) (fun _ => v0_4_4_8) (fun _ => v0_4_5_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_7 : Floor4 α 0 4 6 7 162 :=
  floor4_step 0 4 6 7 162 0 109 116 115 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_7) (fun _ => v0_4_5_7) (fun _ => v0_4_6_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_6 : Floor4 α 0 4 7 6 162 :=
  floor4_step 0 4 7 6 162 0 109 115 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_6) (fun _ => v0_4_6_6) (fun _ => v0_4_7_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_5 : Floor4 α 0 4 8 5 165 :=
  floor4_step 0 4 8 5 165 0 111 116 120 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_5) (fun _ => v0_4_7_5) (fun _ => v0_4_8_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_4 : Floor4 α 0 4 9 4 171 :=
  floor4_step 0 4 9 4 171 0 116 120 127 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_4) (fun _ => v0_4_8_4) (fun _ => v0_4_9_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_10_3 : Floor4 α 0 4 10 3 183 :=
  floor4_step 0 4 10 3 183 0 124 127 142 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_10_3) (fun _ => v0_4_9_3) (fun _ => v0_4_10_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_11_2 : Floor4 α 0 4 11 2 206 :=
  floor4_step 0 4 11 2 206 0 140 142 175 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_11_2) (fun _ => v0_4_10_2) (fun _ => v0_4_11_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_12_1 : Floor4 α 0 4 12 1 255 :=
  floor4_step 0 4 12 1 255 0 174 175 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_12_1) (fun _ => v0_4_11_1) (fun _ => v0_4_12_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_13_0 : Floor4 α 0 4 13 0 360 :=
  floor4_step 0 4 13 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_13_0) (fun _ => v0_4_12_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_12 : Floor4 α 0 5 0 12 360 :=
  floor4_step 0 5 0 12 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_12) (fun _ => floor_zero _) (fun _ => v0_5_0_11) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_11 : Floor4 α 0 5 1 11 259 :=
  floor4_step 0 5 1 11 259 0 175 254 179 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_11) (fun _ => v0_5_0_11) (fun _ => v0_5_1_10) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_10 : Floor4 α 0 5 2 10 214 :=
  floor4_step 0 5 2 10 214 0 142 179 149 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_10) (fun _ => v0_5_1_10) (fun _ => v0_5_2_9) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_9 : Floor4 α 0 5 3 9 193 :=
  floor4_step 0 5 3 9 193 0 127 149 136 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_9) (fun _ => v0_5_2_9) (fun _ => v0_5_3_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_8 : Floor4 α 0 5 4 8 183 :=
  floor4_step 0 5 4 8 183 0 120 136 131 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_8) (fun _ => v0_5_3_8) (fun _ => v0_5_4_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_7 : Floor4 α 0 5 5 7 179 :=
  floor4_step 0 5 5 7 179 0 116 131 129 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_7) (fun _ => v0_5_4_7) (fun _ => v0_5_5_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_6 : Floor4 α 0 5 6 6 177 :=
  floor4_step 0 5 6 6 177 0 115 129 129 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_6) (fun _ => v0_5_5_6) (fun _ => v0_5_6_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_5 : Floor4 α 0 5 7 5 179 :=
  floor4_step 0 5 7 5 179 0 116 129 131 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_5) (fun _ => v0_5_6_5) (fun _ => v0_5_7_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_4 : Floor4 α 0 5 8 4 183 :=
  floor4_step 0 5 8 4 183 0 120 131 136 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_4) (fun _ => v0_5_7_4) (fun _ => v0_5_8_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_3 : Floor4 α 0 5 9 3 193 :=
  floor4_step 0 5 9 3 193 0 127 136 149 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_3) (fun _ => v0_5_8_3) (fun _ => v0_5_9_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_10_2 : Floor4 α 0 5 10 2 214 :=
  floor4_step 0 5 10 2 214 0 142 149 179 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_10_2) (fun _ => v0_5_9_2) (fun _ => v0_5_10_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_11_1 : Floor4 α 0 5 11 1 259 :=
  floor4_step 0 5 11 1 259 0 175 179 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_11_1) (fun _ => v0_5_10_1) (fun _ => v0_5_11_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_12_0 : Floor4 α 0 5 12 0 360 :=
  floor4_step 0 5 12 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_12_0) (fun _ => v0_5_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_11 : Floor4 α 0 6 0 11 360 :=
  floor4_step 0 6 0 11 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_11) (fun _ => floor_zero _) (fun _ => v0_6_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_10 : Floor4 α 0 6 1 10 267 :=
  floor4_step 0 6 1 10 267 0 179 254 187 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_10) (fun _ => v0_6_0_10) (fun _ => v0_6_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_9 : Floor4 α 0 6 2 9 228 :=
  floor4_step 0 6 2 9 228 0 149 187 162 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_9) (fun _ => v0_6_1_9) (fun _ => v0_6_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_8 : Floor4 α 0 6 3 8 212 :=
  floor4_step 0 6 3 8 212 0 136 162 154 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_8) (fun _ => v0_6_2_8) (fun _ => v0_6_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_7 : Floor4 α 0 6 4 7 206 :=
  floor4_step 0 6 4 7 206 0 131 154 152 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_7) (fun _ => v0_6_3_7) (fun _ => v0_6_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_6 : Floor4 α 0 6 5 6 204 :=
  floor4_step 0 6 5 6 204 0 129 152 152 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_6) (fun _ => v0_6_4_6) (fun _ => v0_6_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_5 : Floor4 α 0 6 6 5 204 :=
  floor4_step 0 6 6 5 204 0 129 152 152 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_5) (fun _ => v0_6_5_5) (fun _ => v0_6_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_4 : Floor4 α 0 6 7 4 206 :=
  floor4_step 0 6 7 4 206 0 131 152 154 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_4) (fun _ => v0_6_6_4) (fun _ => v0_6_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_8_3 : Floor4 α 0 6 8 3 212 :=
  floor4_step 0 6 8 3 212 0 136 154 162 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_8_3) (fun _ => v0_6_7_3) (fun _ => v0_6_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_9_2 : Floor4 α 0 6 9 2 228 :=
  floor4_step 0 6 9 2 228 0 149 162 187 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_9_2) (fun _ => v0_6_8_2) (fun _ => v0_6_9_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_10_1 : Floor4 α 0 6 10 1 267 :=
  floor4_step 0 6 10 1 267 0 179 187 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_10_1) (fun _ => v0_6_9_1) (fun _ => v0_6_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_11_0 : Floor4 α 0 6 11 0 360 :=
  floor4_step 0 6 11 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_11_0) (fun _ => v0_6_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_10 : Floor4 α 0 7 0 10 360 :=
  floor4_step 0 7 0 10 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_10) (fun _ => floor_zero _) (fun _ => v0_7_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_9 : Floor4 α 0 7 1 9 279 :=
  floor4_step 0 7 1 9 279 0 187 254 198 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_9) (fun _ => v0_7_0_9) (fun _ => v0_7_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_8 : Floor4 α 0 7 2 8 249 :=
  floor4_step 0 7 2 8 249 0 162 198 181 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_8) (fun _ => v0_7_1_8) (fun _ => v0_7_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_7 : Floor4 α 0 7 3 7 239 :=
  floor4_step 0 7 3 7 239 0 154 181 178 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_7) (fun _ => v0_7_2_7) (fun _ => v0_7_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_6 : Floor4 α 0 7 4 6 238 :=
  floor4_step 0 7 4 6 238 0 152 178 179 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_6) (fun _ => v0_7_3_6) (fun _ => v0_7_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_5 : Floor4 α 0 7 5 5 238 :=
  floor4_step 0 7 5 5 238 0 152 179 179 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_5) (fun _ => v0_7_4_5) (fun _ => v0_7_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_6_4 : Floor4 α 0 7 6 4 238 :=
  floor4_step 0 7 6 4 238 0 152 179 178 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_6_4) (fun _ => v0_7_5_4) (fun _ => v0_7_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_7_3 : Floor4 α 0 7 7 3 239 :=
  floor4_step 0 7 7 3 239 0 154 178 181 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_7_3) (fun _ => v0_7_6_3) (fun _ => v0_7_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_8_2 : Floor4 α 0 7 8 2 249 :=
  floor4_step 0 7 8 2 249 0 162 181 198 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_8_2) (fun _ => v0_7_7_2) (fun _ => v0_7_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_9_1 : Floor4 α 0 7 9 1 279 :=
  floor4_step 0 7 9 1 279 0 187 198 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_9_1) (fun _ => v0_7_8_1) (fun _ => v0_7_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_10_0 : Floor4 α 0 7 10 0 360 :=
  floor4_step 0 7 10 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_10_0) (fun _ => v0_7_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_9 : Floor4 α 0 8 0 9 360 :=
  floor4_step 0 8 0 9 360 0 254 0 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_9) (fun _ => floor_zero _) (fun _ => v0_8_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_8 : Floor4 α 0 8 1 8 294 :=
  floor4_step 0 8 1 8 294 0 198 254 211 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_8) (fun _ => v0_8_0_8) (fun _ => v0_8_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_7 : Floor4 α 0 8 2 7 274 :=
  floor4_step 0 8 2 7 274 0 181 211 202 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_7) (fun _ => v0_8_1_7) (fun _ => v0_8_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_6 : Floor4 α 0 8 3 6 272 :=
  floor4_step 0 8 3 6 272 0 178 202 204 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_6) (fun _ => v0_8_2_6) (fun _ => v0_8_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_5 : Floor4 α 0 8 4 5 274 :=
  floor4_step 0 8 4 5 274 0 179 204 206 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_5) (fun _ => v0_8_3_5) (fun _ => v0_8_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_8_5_4 : Floor4 α 0 8 5 4 274 :=
  floor4_step 0 8 5 4 274 0 179 206 204 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_5_4) (fun _ => v0_8_4_4) (fun _ => v0_8_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_6_3 : Floor4 α 0 8 6 3 272 :=
  floor4_step 0 8 6 3 272 0 178 204 202 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_6_3) (fun _ => v0_8_5_3) (fun _ => v0_8_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_7_2 : Floor4 α 0 8 7 2 274 :=
  floor4_step 0 8 7 2 274 0 181 202 211 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_7_2) (fun _ => v0_8_6_2) (fun _ => v0_8_7_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_8_1 : Floor4 α 0 8 8 1 294 :=
  floor4_step 0 8 8 1 294 0 198 211 254 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_8_1) (fun _ => v0_8_7_1) (fun _ => v0_8_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_9_0 : Floor4 α 0 8 9 0 360 :=
  floor4_step 0 8 9 0 360 0 254 254 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_9_0) (fun _ => v0_8_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_15 : Floor4 α 1 0 0 15 323 :=
  floor4_step 1 0 0 15 323 0 0 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_14) (fun _ => v0_1_0_15) (by decide)
theorem v1_0_1_14 : Floor4 α 1 0 1 14 224 :=
  floor4_step 1 0 1 14 224 116 0 224 151 0 (by decide)
    (fun _ => v0_0_1_14) (fun _ => floor_zero _) (fun _ => v1_0_0_14) (fun _ => v1_0_1_13) (fun _ => floor_zero _) (by decide)
theorem v1_0_2_13 : Floor4 α 1 0 2 13 178 :=
  floor4_step 1 0 2 13 178 0 0 151 119 140 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_13) (fun _ => v1_0_2_12) (fun _ => v0_1_2_13) (by decide)
theorem v1_0_3_12 : Floor4 α 1 0 3 12 156 :=
  floor4_step 1 0 3 12 156 0 0 119 105 124 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_12) (fun _ => v1_0_3_11) (fun _ => v0_1_3_12) (by decide)
theorem v1_0_4_11 : Floor4 α 1 0 4 11 144 :=
  floor4_step 1 0 4 11 144 0 0 105 97 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_11) (fun _ => v1_0_4_10) (fun _ => v0_1_4_11) (by decide)
theorem v1_0_5_10 : Floor4 α 1 0 5 10 137 :=
  floor4_step 1 0 5 10 137 0 0 97 93 111 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_10) (fun _ => v1_0_5_9) (fun _ => v0_1_5_10) (by decide)
theorem v1_0_6_9 : Floor4 α 1 0 6 9 134 :=
  floor4_step 1 0 6 9 134 0 0 93 92 109 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_9) (fun _ => v1_0_6_8) (fun _ => v0_1_6_9) (by decide)
theorem v1_0_7_8 : Floor4 α 1 0 7 8 133 :=
  floor4_step 1 0 7 8 133 74 0 92 92 0 (by decide)
    (fun _ => v0_0_7_8) (fun _ => floor_zero _) (fun _ => v1_0_6_8) (fun _ => v1_0_7_7) (fun _ => floor_zero _) (by decide)
theorem v1_0_8_7 : Floor4 α 1 0 8 7 133 :=
  floor4_step 1 0 8 7 133 74 0 92 92 0 (by decide)
    (fun _ => v0_0_8_7) (fun _ => floor_zero _) (fun _ => v1_0_7_7) (fun _ => v1_0_8_6) (fun _ => floor_zero _) (by decide)
theorem v1_0_9_6 : Floor4 α 1 0 9 6 134 :=
  floor4_step 1 0 9 6 134 0 0 92 93 109 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_6) (fun _ => v1_0_9_5) (fun _ => v0_1_9_6) (by decide)
theorem v1_0_10_5 : Floor4 α 1 0 10 5 137 :=
  floor4_step 1 0 10 5 137 0 0 93 97 111 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_5) (fun _ => v1_0_10_4) (fun _ => v0_1_10_5) (by decide)
theorem v1_0_11_4 : Floor4 α 1 0 11 4 144 :=
  floor4_step 1 0 11 4 144 0 0 97 105 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_10_4) (fun _ => v1_0_11_3) (fun _ => v0_1_11_4) (by decide)
theorem v1_0_12_3 : Floor4 α 1 0 12 3 156 :=
  floor4_step 1 0 12 3 156 0 0 105 119 124 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_11_3) (fun _ => v1_0_12_2) (fun _ => v0_1_12_3) (by decide)
theorem v1_0_13_2 : Floor4 α 1 0 13 2 178 :=
  floor4_step 1 0 13 2 178 0 0 119 151 140 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_2) (fun _ => v1_0_13_1) (fun _ => v0_1_13_2) (by decide)
theorem v1_0_14_1 : Floor4 α 1 0 14 1 224 :=
  floor4_step 1 0 14 1 224 116 0 151 224 0 (by decide)
    (fun _ => v0_0_14_1) (fun _ => floor_zero _) (fun _ => v1_0_13_1) (fun _ => v1_0_14_0) (fun _ => floor_zero _) (by decide)
theorem v1_0_15_0 : Floor4 α 1 0 15 0 323 :=
  floor4_step 1 0 15 0 323 0 0 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_14_0) (fun _ => floor_zero _) (fun _ => v0_1_15_0) (by decide)
theorem v1_1_0_14 : Floor4 α 1 1 0 14 323 :=
  floor4_step 1 1 0 14 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_0_14) (fun _ => floor_zero _) (fun _ => v1_1_0_13) (fun _ => v0_2_0_14) (by decide)
theorem v1_1_1_13 : Floor4 α 1 1 1 13 224 :=
  floor4_step 1 1 1 13 224 116 151 224 151 0 (by decide)
    (fun _ => v0_1_1_13) (fun _ => v1_0_1_13) (fun _ => v1_1_0_13) (fun _ => v1_1_1_12) (fun _ => floor_zero _) (by decide)
theorem v1_1_2_12 : Floor4 α 1 1 2 12 178 :=
  floor4_step 1 1 2 12 178 0 119 151 119 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_12) (fun _ => v1_1_1_12) (fun _ => v1_1_2_11) (fun _ => v0_2_2_12) (by decide)
theorem v1_1_3_11 : Floor4 α 1 1 3 11 156 :=
  floor4_step 1 1 3 11 156 0 105 119 105 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_11) (fun _ => v1_1_2_11) (fun _ => v1_1_3_10) (fun _ => v0_2_3_11) (by decide)
theorem v1_1_4_10 : Floor4 α 1 1 4 10 144 :=
  floor4_step 1 1 4 10 144 0 97 105 97 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_10) (fun _ => v1_1_3_10) (fun _ => v1_1_4_9) (fun _ => v0_2_4_10) (by decide)
theorem v1_1_5_9 : Floor4 α 1 1 5 9 137 :=
  floor4_step 1 1 5 9 137 0 93 97 93 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_9) (fun _ => v1_1_4_9) (fun _ => v1_1_5_8) (fun _ => v0_2_5_9) (by decide)
theorem v1_1_6_8 : Floor4 α 1 1 6 8 134 :=
  floor4_step 1 1 6 8 134 0 92 93 92 109 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_8) (fun _ => v1_1_5_8) (fun _ => v1_1_6_7) (fun _ => v0_2_6_8) (by decide)
theorem v1_1_7_7 : Floor4 α 1 1 7 7 133 :=
  floor4_step 1 1 7 7 133 74 92 92 92 0 (by decide)
    (fun _ => v0_1_7_7) (fun _ => v1_0_7_7) (fun _ => v1_1_6_7) (fun _ => v1_1_7_6) (fun _ => floor_zero _) (by decide)
theorem v1_1_8_6 : Floor4 α 1 1 8 6 134 :=
  floor4_step 1 1 8 6 134 0 92 92 93 109 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_8_6) (fun _ => v1_1_7_6) (fun _ => v1_1_8_5) (fun _ => v0_2_8_6) (by decide)
theorem v1_1_9_5 : Floor4 α 1 1 9 5 137 :=
  floor4_step 1 1 9 5 137 0 93 93 97 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_5) (fun _ => v1_1_8_5) (fun _ => v1_1_9_4) (fun _ => v0_2_9_5) (by decide)
theorem v1_1_10_4 : Floor4 α 1 1 10 4 144 :=
  floor4_step 1 1 10 4 144 0 97 97 105 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_10_4) (fun _ => v1_1_9_4) (fun _ => v1_1_10_3) (fun _ => v0_2_10_4) (by decide)
theorem v1_1_11_3 : Floor4 α 1 1 11 3 156 :=
  floor4_step 1 1 11 3 156 0 105 105 119 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_11_3) (fun _ => v1_1_10_3) (fun _ => v1_1_11_2) (fun _ => v0_2_11_3) (by decide)
theorem v1_1_12_2 : Floor4 α 1 1 12 2 178 :=
  floor4_step 1 1 12 2 178 0 119 119 151 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_12_2) (fun _ => v1_1_11_2) (fun _ => v1_1_12_1) (fun _ => v0_2_12_2) (by decide)
theorem v1_1_13_1 : Floor4 α 1 1 13 1 224 :=
  floor4_step 1 1 13 1 224 116 151 151 224 0 (by decide)
    (fun _ => v0_1_13_1) (fun _ => v1_0_13_1) (fun _ => v1_1_12_1) (fun _ => v1_1_13_0) (fun _ => floor_zero _) (by decide)
theorem v1_1_14_0 : Floor4 α 1 1 14 0 323 :=
  floor4_step 1 1 14 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_14_0) (fun _ => v1_1_13_0) (fun _ => floor_zero _) (fun _ => v0_2_14_0) (by decide)
theorem v1_2_0_13 : Floor4 α 1 2 0 13 323 :=
  floor4_step 1 2 0 13 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_0_13) (fun _ => floor_zero _) (fun _ => v1_2_0_12) (fun _ => v0_3_0_13) (by decide)
theorem v1_2_1_12 : Floor4 α 1 2 1 12 224 :=
  floor4_step 1 2 1 12 224 116 151 224 151 0 (by decide)
    (fun _ => v0_2_1_12) (fun _ => v1_1_1_12) (fun _ => v1_2_0_12) (fun _ => v1_2_1_11) (fun _ => floor_zero _) (by decide)
theorem v1_2_2_11 : Floor4 α 1 2 2 11 179 :=
  floor4_step 1 2 2 11 179 0 119 151 120 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_11) (fun _ => v1_2_1_11) (fun _ => v1_2_2_10) (fun _ => v0_3_2_11) (by decide)
theorem v1_2_3_10 : Floor4 α 1 2 3 10 157 :=
  floor4_step 1 2 3 10 157 0 105 120 106 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_10) (fun _ => v1_2_2_10) (fun _ => v1_2_3_9) (fun _ => v0_3_3_10) (by decide)
theorem v1_2_4_9 : Floor4 α 1 2 4 9 145 :=
  floor4_step 1 2 4 9 145 0 97 106 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_9) (fun _ => v1_2_3_9) (fun _ => v1_2_4_8) (fun _ => v0_3_4_9) (by decide)
theorem v1_2_5_8 : Floor4 α 1 2 5 8 139 :=
  floor4_step 1 2 5 8 139 0 93 98 95 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_8) (fun _ => v1_2_4_8) (fun _ => v1_2_5_7) (fun _ => v0_3_5_8) (by decide)
theorem v1_2_6_7 : Floor4 α 1 2 6 7 137 :=
  floor4_step 1 2 6 7 137 0 92 95 95 109 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_7) (fun _ => v1_2_5_7) (fun _ => v1_2_6_6) (fun _ => v0_3_6_7) (by decide)
theorem v1_2_7_6 : Floor4 α 1 2 7 6 137 :=
  floor4_step 1 2 7 6 137 0 92 95 95 109 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_7_6) (fun _ => v1_2_6_6) (fun _ => v1_2_7_5) (fun _ => v0_3_7_6) (by decide)
theorem v1_2_8_5 : Floor4 α 1 2 8 5 139 :=
  floor4_step 1 2 8 5 139 0 93 95 98 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_8_5) (fun _ => v1_2_7_5) (fun _ => v1_2_8_4) (fun _ => v0_3_8_5) (by decide)
theorem v1_2_9_4 : Floor4 α 1 2 9 4 145 :=
  floor4_step 1 2 9 4 145 0 97 98 106 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_9_4) (fun _ => v1_2_8_4) (fun _ => v1_2_9_3) (fun _ => v0_3_9_4) (by decide)
theorem v1_2_10_3 : Floor4 α 1 2 10 3 157 :=
  floor4_step 1 2 10 3 157 0 105 106 120 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_10_3) (fun _ => v1_2_9_3) (fun _ => v1_2_10_2) (fun _ => v0_3_10_3) (by decide)
theorem v1_2_11_2 : Floor4 α 1 2 11 2 179 :=
  floor4_step 1 2 11 2 179 0 119 120 151 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_11_2) (fun _ => v1_2_10_2) (fun _ => v1_2_11_1) (fun _ => v0_3_11_2) (by decide)
theorem v1_2_12_1 : Floor4 α 1 2 12 1 224 :=
  floor4_step 1 2 12 1 224 116 151 151 224 0 (by decide)
    (fun _ => v0_2_12_1) (fun _ => v1_1_12_1) (fun _ => v1_2_11_1) (fun _ => v1_2_12_0) (fun _ => floor_zero _) (by decide)
theorem v1_2_13_0 : Floor4 α 1 2 13 0 323 :=
  floor4_step 1 2 13 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_13_0) (fun _ => v1_2_12_0) (fun _ => floor_zero _) (fun _ => v0_3_13_0) (by decide)
theorem v1_3_0_12 : Floor4 α 1 3 0 12 323 :=
  floor4_step 1 3 0 12 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_0_12) (fun _ => floor_zero _) (fun _ => v1_3_0_11) (fun _ => v0_4_0_12) (by decide)
theorem v1_3_1_11 : Floor4 α 1 3 1 11 226 :=
  floor4_step 1 3 1 11 226 116 151 224 153 0 (by decide)
    (fun _ => v0_3_1_11) (fun _ => v1_2_1_11) (fun _ => v1_3_0_11) (fun _ => v1_3_1_10) (fun _ => floor_zero _) (by decide)
theorem v1_3_2_10 : Floor4 α 1 3 2 10 183 :=
  floor4_step 1 3 2 10 183 0 120 153 124 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_2_10) (fun _ => v1_3_1_10) (fun _ => v1_3_2_9) (fun _ => v0_4_2_10) (by decide)
theorem v1_3_3_9 : Floor4 α 1 3 3 9 163 :=
  floor4_step 1 3 3 9 163 0 106 124 112 127 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_9) (fun _ => v1_3_2_9) (fun _ => v1_3_3_8) (fun _ => v0_4_3_9) (by decide)
theorem v1_3_4_8 : Floor4 α 1 3 4 8 153 :=
  floor4_step 1 3 4 8 153 0 98 112 106 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_4_8) (fun _ => v1_3_3_8) (fun _ => v1_3_4_7) (fun _ => v0_4_4_8) (by decide)
theorem v1_3_5_7 : Floor4 α 1 3 5 7 148 :=
  floor4_step 1 3 5 7 148 75 95 106 104 0 (by decide)
    (fun _ => v0_3_5_7) (fun _ => v1_2_5_7) (fun _ => v1_3_4_7) (fun _ => v1_3_5_6) (fun _ => floor_zero _) (by decide)
theorem v1_3_6_6 : Floor4 α 1 3 6 6 147 :=
  floor4_step 1 3 6 6 147 74 95 104 104 0 (by decide)
    (fun _ => v0_3_6_6) (fun _ => v1_2_6_6) (fun _ => v1_3_5_6) (fun _ => v1_3_6_5) (fun _ => floor_zero _) (by decide)
theorem v1_3_7_5 : Floor4 α 1 3 7 5 148 :=
  floor4_step 1 3 7 5 148 75 95 104 106 0 (by decide)
    (fun _ => v0_3_7_5) (fun _ => v1_2_7_5) (fun _ => v1_3_6_5) (fun _ => v1_3_7_4) (fun _ => floor_zero _) (by decide)
theorem v1_3_8_4 : Floor4 α 1 3 8 4 153 :=
  floor4_step 1 3 8 4 153 0 98 106 112 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_8_4) (fun _ => v1_3_7_4) (fun _ => v1_3_8_3) (fun _ => v0_4_8_4) (by decide)
theorem v1_3_9_3 : Floor4 α 1 3 9 3 163 :=
  floor4_step 1 3 9 3 163 0 106 112 124 127 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_9_3) (fun _ => v1_3_8_3) (fun _ => v1_3_9_2) (fun _ => v0_4_9_3) (by decide)
theorem v1_3_10_2 : Floor4 α 1 3 10 2 183 :=
  floor4_step 1 3 10 2 183 0 120 124 153 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_10_2) (fun _ => v1_3_9_2) (fun _ => v1_3_10_1) (fun _ => v0_4_10_2) (by decide)
theorem v1_3_11_1 : Floor4 α 1 3 11 1 226 :=
  floor4_step 1 3 11 1 226 116 151 153 224 0 (by decide)
    (fun _ => v0_3_11_1) (fun _ => v1_2_11_1) (fun _ => v1_3_10_1) (fun _ => v1_3_11_0) (fun _ => floor_zero _) (by decide)
theorem v1_3_12_0 : Floor4 α 1 3 12 0 323 :=
  floor4_step 1 3 12 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_12_0) (fun _ => v1_3_11_0) (fun _ => floor_zero _) (fun _ => v0_4_12_0) (by decide)
theorem v1_4_0_11 : Floor4 α 1 4 0 11 323 :=
  floor4_step 1 4 0 11 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_0_11) (fun _ => floor_zero _) (fun _ => v1_4_0_10) (fun _ => v0_5_0_11) (by decide)
theorem v1_4_1_10 : Floor4 α 1 4 1 10 232 :=
  floor4_step 1 4 1 10 232 117 153 224 159 0 (by decide)
    (fun _ => v0_4_1_10) (fun _ => v1_3_1_10) (fun _ => v1_4_0_10) (fun _ => v1_4_1_9) (fun _ => floor_zero _) (by decide)
theorem v1_4_2_9 : Floor4 α 1 4 2 9 194 :=
  floor4_step 1 4 2 9 194 0 124 159 134 149 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_9) (fun _ => v1_4_1_9) (fun _ => v1_4_2_8) (fun _ => v0_5_2_9) (by decide)
theorem v1_4_3_8 : Floor4 α 1 4 3 8 177 :=
  floor4_step 1 4 3 8 177 0 112 134 125 136 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_8) (fun _ => v1_4_2_8) (fun _ => v1_4_3_7) (fun _ => v0_5_3_8) (by decide)
theorem v1_4_4_7 : Floor4 α 1 4 4 7 171 :=
  floor4_step 1 4 4 7 171 0 106 125 123 131 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_7) (fun _ => v1_4_3_7) (fun _ => v1_4_4_6) (fun _ => v0_5_4_7) (by decide)
theorem v1_4_5_6 : Floor4 α 1 4 5 6 169 :=
  floor4_step 1 4 5 6 169 0 104 123 122 129 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_6) (fun _ => v1_4_4_6) (fun _ => v1_4_5_5) (fun _ => v0_5_5_6) (by decide)
theorem v1_4_6_5 : Floor4 α 1 4 6 5 169 :=
  floor4_step 1 4 6 5 169 0 104 122 123 129 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_6_5) (fun _ => v1_4_5_5) (fun _ => v1_4_6_4) (fun _ => v0_5_6_5) (by decide)
theorem v1_4_7_4 : Floor4 α 1 4 7 4 171 :=
  floor4_step 1 4 7 4 171 0 106 123 125 131 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_7_4) (fun _ => v1_4_6_4) (fun _ => v1_4_7_3) (fun _ => v0_5_7_4) (by decide)
theorem v1_4_8_3 : Floor4 α 1 4 8 3 177 :=
  floor4_step 1 4 8 3 177 0 112 125 134 136 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_8_3) (fun _ => v1_4_7_3) (fun _ => v1_4_8_2) (fun _ => v0_5_8_3) (by decide)
theorem v1_4_9_2 : Floor4 α 1 4 9 2 194 :=
  floor4_step 1 4 9 2 194 0 124 134 159 149 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_9_2) (fun _ => v1_4_8_2) (fun _ => v1_4_9_1) (fun _ => v0_5_9_2) (by decide)
theorem v1_4_10_1 : Floor4 α 1 4 10 1 232 :=
  floor4_step 1 4 10 1 232 117 153 159 224 0 (by decide)
    (fun _ => v0_4_10_1) (fun _ => v1_3_10_1) (fun _ => v1_4_9_1) (fun _ => v1_4_10_0) (fun _ => floor_zero _) (by decide)
theorem v1_4_11_0 : Floor4 α 1 4 11 0 323 :=
  floor4_step 1 4 11 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_11_0) (fun _ => v1_4_10_0) (fun _ => floor_zero _) (fun _ => v0_5_11_0) (by decide)
theorem v1_5_0_10 : Floor4 α 1 5 0 10 323 :=
  floor4_step 1 5 0 10 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_10) (fun _ => floor_zero _) (fun _ => v1_5_0_9) (fun _ => v0_6_0_10) (by decide)
theorem v1_5_1_9 : Floor4 α 1 5 1 9 243 :=
  floor4_step 1 5 1 9 243 0 159 224 169 187 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_9) (fun _ => v1_5_0_9) (fun _ => v1_5_1_8) (fun _ => v0_6_1_9) (by decide)
theorem v1_5_2_8 : Floor4 α 1 5 2 8 212 :=
  floor4_step 1 5 2 8 212 0 134 169 151 162 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_8) (fun _ => v1_5_1_8) (fun _ => v1_5_2_7) (fun _ => v0_6_2_8) (by decide)
theorem v1_5_3_7 : Floor4 α 1 5 3 7 202 :=
  floor4_step 1 5 3 7 202 0 125 151 147 154 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_7) (fun _ => v1_5_2_7) (fun _ => v1_5_3_6) (fun _ => v0_6_3_7) (by decide)
theorem v1_5_4_6 : Floor4 α 1 5 4 6 200 :=
  floor4_step 1 5 4 6 200 0 123 147 147 152 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_6) (fun _ => v1_5_3_6) (fun _ => v1_5_4_5) (fun _ => v0_6_4_6) (by decide)
theorem v1_5_5_5 : Floor4 α 1 5 5 5 199 :=
  floor4_step 1 5 5 5 199 0 122 147 147 152 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_5) (fun _ => v1_5_4_5) (fun _ => v1_5_5_4) (fun _ => v0_6_5_5) (by decide)
theorem v1_5_6_4 : Floor4 α 1 5 6 4 200 :=
  floor4_step 1 5 6 4 200 0 123 147 147 152 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_4) (fun _ => v1_5_5_4) (fun _ => v1_5_6_3) (fun _ => v0_6_6_4) (by decide)
theorem v1_5_7_3 : Floor4 α 1 5 7 3 202 :=
  floor4_step 1 5 7 3 202 0 125 147 151 154 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_7_3) (fun _ => v1_5_6_3) (fun _ => v1_5_7_2) (fun _ => v0_6_7_3) (by decide)
theorem v1_5_8_2 : Floor4 α 1 5 8 2 212 :=
  floor4_step 1 5 8 2 212 0 134 151 169 162 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_8_2) (fun _ => v1_5_7_2) (fun _ => v1_5_8_1) (fun _ => v0_6_8_2) (by decide)
theorem v1_5_9_1 : Floor4 α 1 5 9 1 243 :=
  floor4_step 1 5 9 1 243 0 159 169 224 187 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_9_1) (fun _ => v1_5_8_1) (fun _ => v1_5_9_0) (fun _ => v0_6_9_1) (by decide)
theorem v1_5_10_0 : Floor4 α 1 5 10 0 323 :=
  floor4_step 1 5 10 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_10_0) (fun _ => v1_5_9_0) (fun _ => floor_zero _) (fun _ => v0_6_10_0) (by decide)
theorem v1_6_0_9 : Floor4 α 1 6 0 9 323 :=
  floor4_step 1 6 0 9 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_9) (fun _ => floor_zero _) (fun _ => v1_6_0_8) (fun _ => v0_7_0_9) (by decide)
theorem v1_6_1_8 : Floor4 α 1 6 1 8 257 :=
  floor4_step 1 6 1 8 257 0 169 224 180 198 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_8) (fun _ => v1_6_0_8) (fun _ => v1_6_1_7) (fun _ => v0_7_1_8) (by decide)
theorem v1_6_2_7 : Floor4 α 1 6 2 7 236 :=
  floor4_step 1 6 2 7 236 0 151 180 171 181 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_7) (fun _ => v1_6_1_7) (fun _ => v1_6_2_6) (fun _ => v0_7_2_7) (by decide)
theorem v1_6_3_6 : Floor4 α 1 6 3 6 232 :=
  floor4_step 1 6 3 6 232 0 147 171 172 178 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_3_6) (fun _ => v1_6_2_6) (fun _ => v1_6_3_5) (fun _ => v0_7_3_6) (by decide)
theorem v1_6_4_5 : Floor4 α 1 6 4 5 234 :=
  floor4_step 1 6 4 5 234 0 147 172 174 179 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_4_5) (fun _ => v1_6_3_5) (fun _ => v1_6_4_4) (fun _ => v0_7_4_5) (by decide)
theorem v1_6_5_4 : Floor4 α 1 6 5 4 234 :=
  floor4_step 1 6 5 4 234 0 147 174 172 179 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_5_4) (fun _ => v1_6_4_4) (fun _ => v1_6_5_3) (fun _ => v0_7_5_4) (by decide)
theorem v1_6_6_3 : Floor4 α 1 6 6 3 232 :=
  floor4_step 1 6 6 3 232 0 147 172 171 178 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_6_3) (fun _ => v1_6_5_3) (fun _ => v1_6_6_2) (fun _ => v0_7_6_3) (by decide)
theorem v1_6_7_2 : Floor4 α 1 6 7 2 236 :=
  floor4_step 1 6 7 2 236 0 151 171 180 181 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_7_2) (fun _ => v1_6_6_2) (fun _ => v1_6_7_1) (fun _ => v0_7_7_2) (by decide)
theorem v1_6_8_1 : Floor4 α 1 6 8 1 257 :=
  floor4_step 1 6 8 1 257 0 169 180 224 198 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_8_1) (fun _ => v1_6_7_1) (fun _ => v1_6_8_0) (fun _ => v0_7_8_1) (by decide)
theorem v1_6_9_0 : Floor4 α 1 6 9 0 323 :=
  floor4_step 1 6 9 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_9_0) (fun _ => v1_6_8_0) (fun _ => floor_zero _) (fun _ => v0_7_9_0) (by decide)
theorem v1_7_0_8 : Floor4 α 1 7 0 8 323 :=
  floor4_step 1 7 0 8 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_0_8) (fun _ => floor_zero _) (fun _ => v1_7_0_7) (fun _ => v0_8_0_8) (by decide)
theorem v1_7_1_7 : Floor4 α 1 7 1 7 272 :=
  floor4_step 1 7 1 7 272 0 180 224 193 211 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_1_7) (fun _ => v1_7_0_7) (fun _ => v1_7_1_6) (fun _ => v0_8_1_7) (by decide)
theorem v1_7_2_6 : Floor4 α 1 7 2 6 262 :=
  floor4_step 1 7 2 6 262 0 171 193 192 202 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_2_6) (fun _ => v1_7_1_6) (fun _ => v1_7_2_5) (fun _ => v0_8_2_6) (by decide)
theorem v1_7_3_5 : Floor4 α 1 7 3 5 264 :=
  floor4_step 1 7 3 5 264 0 172 192 196 204 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_3_5) (fun _ => v1_7_2_5) (fun _ => v1_7_3_4) (fun _ => v0_8_3_5) (by decide)
theorem v1_7_4_4 : Floor4 α 1 7 4 4 267 :=
  floor4_step 1 7 4 4 267 0 174 196 196 206 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_4_4) (fun _ => v1_7_3_4) (fun _ => v1_7_4_3) (fun _ => v0_8_4_4) (by decide)
theorem v1_7_5_3 : Floor4 α 1 7 5 3 264 :=
  floor4_step 1 7 5 3 264 0 172 196 192 204 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_5_3) (fun _ => v1_7_4_3) (fun _ => v1_7_5_2) (fun _ => v0_8_5_3) (by decide)
theorem v1_7_6_2 : Floor4 α 1 7 6 2 262 :=
  floor4_step 1 7 6 2 262 0 171 192 193 202 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_6_2) (fun _ => v1_7_5_2) (fun _ => v1_7_6_1) (fun _ => v0_8_6_2) (by decide)
theorem v1_7_7_1 : Floor4 α 1 7 7 1 272 :=
  floor4_step 1 7 7 1 272 0 180 193 224 211 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_7_1) (fun _ => v1_7_6_1) (fun _ => v1_7_7_0) (fun _ => v0_8_7_1) (by decide)
theorem v1_7_8_0 : Floor4 α 1 7 8 0 323 :=
  floor4_step 1 7 8 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_8_0) (fun _ => v1_7_7_0) (fun _ => floor_zero _) (fun _ => v0_8_8_0) (by decide)
theorem v1_8_0_7 : Floor4 α 1 8 0 7 323 :=
  floor4_step 1 8 0 7 323 0 224 0 224 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_0_7) (fun _ => floor_zero _) (fun _ => v1_8_0_6) (fun _ => v0_9_0_7) (by decide)
theorem v1_8_1_6 : Floor4 α 1 8 1 6 288 :=
  floor4_step 1 8 1 6 288 0 193 224 205 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_1_6) (fun _ => v1_8_0_6) (fun _ => v1_8_1_5) (fun _ => v0_9_1_6) (by decide)
theorem v1_8_2_5 : Floor4 α 1 8 2 5 287 :=
  floor4_step 1 8 2 5 287 0 192 205 210 222 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_2_5) (fun _ => v1_8_1_5) (fun _ => v1_8_2_4) (fun _ => v0_9_2_5) (by decide)
theorem v1_8_3_4 : Floor4 α 1 8 3 4 292 :=
  floor4_step 1 8 3 4 292 0 196 210 212 226 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_3_4) (fun _ => v1_8_2_4) (fun _ => v1_8_3_3) (fun _ => v0_9_3_4) (by decide)
theorem v1_8_4_3 : Floor4 α 1 8 4 3 292 :=
  floor4_step 1 8 4 3 292 0 196 212 210 226 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_4_3) (fun _ => v1_8_3_3) (fun _ => v1_8_4_2) (fun _ => v0_9_4_3) (by decide)
theorem v1_8_5_2 : Floor4 α 1 8 5 2 287 :=
  floor4_step 1 8 5 2 287 0 192 210 205 222 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_5_2) (fun _ => v1_8_4_2) (fun _ => v1_8_5_1) (fun _ => v0_9_5_2) (by decide)
theorem v1_8_6_1 : Floor4 α 1 8 6 1 288 :=
  floor4_step 1 8 6 1 288 0 193 205 224 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_6_1) (fun _ => v1_8_5_1) (fun _ => v1_8_6_0) (fun _ => v0_9_6_1) (by decide)
theorem v1_8_7_0 : Floor4 α 1 8 7 0 323 :=
  floor4_step 1 8 7 0 323 0 224 224 0 254 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_7_0) (fun _ => v1_8_6_0) (fun _ => floor_zero _) (fun _ => v0_9_7_0) (by decide)
theorem v2_0_0_13 : Floor4 α 2 0 0 13 289 :=
  floor4_step 2 0 0 13 289 0 0 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_12) (fun _ => v1_1_0_13) (by decide)
theorem v2_0_1_12 : Floor4 α 2 0 1 12 197 :=
  floor4_step 2 0 1 12 197 0 0 197 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_12) (fun _ => v2_0_1_11) (fun _ => v1_1_1_12) (by decide)
theorem v2_0_2_11 : Floor4 α 2 0 2 11 153 :=
  floor4_step 2 0 2 11 153 0 0 130 100 119 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_11) (fun _ => v2_0_2_10) (fun _ => v1_1_2_11) (by decide)
theorem v2_0_3_10 : Floor4 α 2 0 3 10 132 :=
  floor4_step 2 0 3 10 132 0 0 100 86 105 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_10) (fun _ => v2_0_3_9) (fun _ => v1_1_3_10) (by decide)
theorem v2_0_4_9 : Floor4 α 2 0 4 9 121 :=
  floor4_step 2 0 4 9 121 0 0 86 80 97 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_9) (fun _ => v2_0_4_8) (fun _ => v1_1_4_9) (by decide)
theorem v2_0_5_8 : Floor4 α 2 0 5 8 117 :=
  floor4_step 2 0 5 8 117 0 0 80 78 93 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_8) (fun _ => v2_0_5_7) (fun _ => v1_1_5_8) (by decide)
theorem v2_0_6_7 : Floor4 α 2 0 6 7 115 :=
  floor4_step 2 0 6 7 115 0 0 78 77 92 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_7) (fun _ => v2_0_6_6) (fun _ => v1_1_6_7) (by decide)
theorem v2_0_7_6 : Floor4 α 2 0 7 6 115 :=
  floor4_step 2 0 7 6 115 0 0 77 78 92 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_6) (fun _ => v2_0_7_5) (fun _ => v1_1_7_6) (by decide)
theorem v2_0_8_5 : Floor4 α 2 0 8 5 117 :=
  floor4_step 2 0 8 5 117 0 0 78 80 93 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_5) (fun _ => v2_0_8_4) (fun _ => v1_1_8_5) (by decide)
theorem v2_0_9_4 : Floor4 α 2 0 9 4 121 :=
  floor4_step 2 0 9 4 121 0 0 80 86 97 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_4) (fun _ => v2_0_9_3) (fun _ => v1_1_9_4) (by decide)
theorem v2_0_10_3 : Floor4 α 2 0 10 3 132 :=
  floor4_step 2 0 10 3 132 0 0 86 100 105 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_3) (fun _ => v2_0_10_2) (fun _ => v1_1_10_3) (by decide)
theorem v2_0_11_2 : Floor4 α 2 0 11 2 153 :=
  floor4_step 2 0 11 2 153 0 0 100 130 119 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_2) (fun _ => v2_0_11_1) (fun _ => v1_1_11_2) (by decide)
theorem v2_0_12_1 : Floor4 α 2 0 12 1 197 :=
  floor4_step 2 0 12 1 197 0 0 130 197 151 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_11_1) (fun _ => v2_0_12_0) (fun _ => v1_1_12_1) (by decide)
theorem v2_0_13_0 : Floor4 α 2 0 13 0 289 :=
  floor4_step 2 0 13 0 289 0 0 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_12_0) (fun _ => floor_zero _) (fun _ => v1_1_13_0) (by decide)
theorem v2_1_0_12 : Floor4 α 2 1 0 12 289 :=
  floor4_step 2 1 0 12 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_12) (fun _ => floor_zero _) (fun _ => v2_1_0_11) (fun _ => v1_2_0_12) (by decide)
theorem v2_1_1_11 : Floor4 α 2 1 1 11 197 :=
  floor4_step 2 1 1 11 197 0 130 197 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_11) (fun _ => v2_1_0_11) (fun _ => v2_1_1_10) (fun _ => v1_2_1_11) (by decide)
theorem v2_1_2_10 : Floor4 α 2 1 2 10 155 :=
  floor4_step 2 1 2 10 155 0 100 130 102 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_10) (fun _ => v2_1_1_10) (fun _ => v2_1_2_9) (fun _ => v1_2_2_10) (by decide)
theorem v2_1_3_9 : Floor4 α 2 1 3 9 135 :=
  floor4_step 2 1 3 9 135 0 86 102 89 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_9) (fun _ => v2_1_2_9) (fun _ => v2_1_3_8) (fun _ => v1_2_3_9) (by decide)
theorem v2_1_4_8 : Floor4 α 2 1 4 8 125 :=
  floor4_step 2 1 4 8 125 0 80 89 84 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_8) (fun _ => v2_1_3_8) (fun _ => v2_1_4_7) (fun _ => v1_2_4_8) (by decide)
theorem v2_1_5_7 : Floor4 α 2 1 5 7 122 :=
  floor4_step 2 1 5 7 122 0 78 84 83 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_7) (fun _ => v2_1_4_7) (fun _ => v2_1_5_6) (fun _ => v1_2_5_7) (by decide)
theorem v2_1_6_6 : Floor4 α 2 1 6 6 122 :=
  floor4_step 2 1 6 6 122 0 77 83 83 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_6) (fun _ => v2_1_5_6) (fun _ => v2_1_6_5) (fun _ => v1_2_6_6) (by decide)
theorem v2_1_7_5 : Floor4 α 2 1 7 5 122 :=
  floor4_step 2 1 7 5 122 0 78 83 84 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_5) (fun _ => v2_1_6_5) (fun _ => v2_1_7_4) (fun _ => v1_2_7_5) (by decide)
theorem v2_1_8_4 : Floor4 α 2 1 8 4 125 :=
  floor4_step 2 1 8 4 125 0 80 84 89 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_4) (fun _ => v2_1_7_4) (fun _ => v2_1_8_3) (fun _ => v1_2_8_4) (by decide)
theorem v2_1_9_3 : Floor4 α 2 1 9 3 135 :=
  floor4_step 2 1 9 3 135 0 86 89 102 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_3) (fun _ => v2_1_8_3) (fun _ => v2_1_9_2) (fun _ => v1_2_9_3) (by decide)
theorem v2_1_10_2 : Floor4 α 2 1 10 2 155 :=
  floor4_step 2 1 10 2 155 0 100 102 130 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_10_2) (fun _ => v2_1_9_2) (fun _ => v2_1_10_1) (fun _ => v1_2_10_2) (by decide)
theorem v2_1_11_1 : Floor4 α 2 1 11 1 197 :=
  floor4_step 2 1 11 1 197 0 130 130 197 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_11_1) (fun _ => v2_1_10_1) (fun _ => v2_1_11_0) (fun _ => v1_2_11_1) (by decide)
theorem v2_1_12_0 : Floor4 α 2 1 12 0 289 :=
  floor4_step 2 1 12 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_12_0) (fun _ => v2_1_11_0) (fun _ => floor_zero _) (fun _ => v1_2_12_0) (by decide)
theorem v2_2_0_11 : Floor4 α 2 2 0 11 289 :=
  floor4_step 2 2 0 11 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_11) (fun _ => floor_zero _) (fun _ => v2_2_0_10) (fun _ => v1_3_0_11) (by decide)
theorem v2_2_1_10 : Floor4 α 2 2 1 10 200 :=
  floor4_step 2 2 1 10 200 0 130 197 132 153 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_10) (fun _ => v2_2_0_10) (fun _ => v2_2_1_9) (fun _ => v1_3_1_10) (by decide)
theorem v2_2_2_9 : Floor4 α 2 2 2 9 161 :=
  floor4_step 2 2 2 9 161 0 102 132 107 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_9) (fun _ => v2_2_1_9) (fun _ => v2_2_2_8) (fun _ => v1_3_2_9) (by decide)
theorem v2_2_3_8 : Floor4 α 2 2 3 8 145 :=
  floor4_step 2 2 3 8 145 0 89 107 99 112 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_8) (fun _ => v2_2_2_8) (fun _ => v2_2_3_7) (fun _ => v1_3_3_8) (by decide)
theorem v2_2_4_7 : Floor4 α 2 2 4 7 139 :=
  floor4_step 2 2 4 7 139 0 84 99 97 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_7) (fun _ => v2_2_3_7) (fun _ => v2_2_4_6) (fun _ => v1_3_4_7) (by decide)
theorem v2_2_5_6 : Floor4 α 2 2 5 6 138 :=
  floor4_step 2 2 5 6 138 0 83 97 97 104 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_6) (fun _ => v2_2_4_6) (fun _ => v2_2_5_5) (fun _ => v1_3_5_6) (by decide)
theorem v2_2_6_5 : Floor4 α 2 2 6 5 138 :=
  floor4_step 2 2 6 5 138 0 83 97 97 104 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_5) (fun _ => v2_2_5_5) (fun _ => v2_2_6_4) (fun _ => v1_3_6_5) (by decide)
theorem v2_2_7_4 : Floor4 α 2 2 7 4 139 :=
  floor4_step 2 2 7 4 139 0 84 97 99 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_4) (fun _ => v2_2_6_4) (fun _ => v2_2_7_3) (fun _ => v1_3_7_4) (by decide)
theorem v2_2_8_3 : Floor4 α 2 2 8 3 145 :=
  floor4_step 2 2 8 3 145 0 89 99 107 112 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_3) (fun _ => v2_2_7_3) (fun _ => v2_2_8_2) (fun _ => v1_3_8_3) (by decide)
theorem v2_2_9_2 : Floor4 α 2 2 9 2 161 :=
  floor4_step 2 2 9 2 161 0 102 107 132 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_9_2) (fun _ => v2_2_8_2) (fun _ => v2_2_9_1) (fun _ => v1_3_9_2) (by decide)
theorem v2_2_10_1 : Floor4 α 2 2 10 1 200 :=
  floor4_step 2 2 10 1 200 0 130 132 197 153 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_10_1) (fun _ => v2_2_9_1) (fun _ => v2_2_10_0) (fun _ => v1_3_10_1) (by decide)
theorem v2_2_11_0 : Floor4 α 2 2 11 0 289 :=
  floor4_step 2 2 11 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_11_0) (fun _ => v2_2_10_0) (fun _ => floor_zero _) (fun _ => v1_3_11_0) (by decide)
theorem v2_3_0_10 : Floor4 α 2 3 0 10 289 :=
  floor4_step 2 3 0 10 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_10) (fun _ => floor_zero _) (fun _ => v2_3_0_9) (fun _ => v1_4_0_10) (by decide)
theorem v2_3_1_9 : Floor4 α 2 3 1 9 208 :=
  floor4_step 2 3 1 9 208 0 132 197 140 159 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_9) (fun _ => v2_3_0_9) (fun _ => v2_3_1_8) (fun _ => v1_4_1_9) (by decide)
theorem v2_3_2_8 : Floor4 α 2 3 2 8 176 :=
  floor4_step 2 3 2 8 176 0 107 140 121 134 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_8) (fun _ => v2_3_1_8) (fun _ => v2_3_2_7) (fun _ => v1_4_2_8) (by decide)
theorem v2_3_3_7 : Floor4 α 2 3 3 7 165 :=
  floor4_step 2 3 3 7 165 0 99 121 117 125 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_7) (fun _ => v2_3_2_7) (fun _ => v2_3_3_6) (fun _ => v1_4_3_7) (by decide)
theorem v2_3_4_6 : Floor4 α 2 3 4 6 164 :=
  floor4_step 2 3 4 6 164 0 97 117 118 123 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_6) (fun _ => v2_3_3_6) (fun _ => v2_3_4_5) (fun _ => v1_4_4_6) (by decide)
theorem v2_3_5_5 : Floor4 α 2 3 5 5 164 :=
  floor4_step 2 3 5 5 164 0 97 118 118 122 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_5) (fun _ => v2_3_4_5) (fun _ => v2_3_5_4) (fun _ => v1_4_5_5) (by decide)
theorem v2_3_6_4 : Floor4 α 2 3 6 4 164 :=
  floor4_step 2 3 6 4 164 0 97 118 117 123 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_4) (fun _ => v2_3_5_4) (fun _ => v2_3_6_3) (fun _ => v1_4_6_4) (by decide)
theorem v2_3_7_3 : Floor4 α 2 3 7 3 165 :=
  floor4_step 2 3 7 3 165 0 99 117 121 125 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_7_3) (fun _ => v2_3_6_3) (fun _ => v2_3_7_2) (fun _ => v1_4_7_3) (by decide)
theorem v2_3_8_2 : Floor4 α 2 3 8 2 176 :=
  floor4_step 2 3 8 2 176 0 107 121 140 134 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_8_2) (fun _ => v2_3_7_2) (fun _ => v2_3_8_1) (fun _ => v1_4_8_2) (by decide)
theorem v2_3_9_1 : Floor4 α 2 3 9 1 208 :=
  floor4_step 2 3 9 1 208 0 132 140 197 159 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_9_1) (fun _ => v2_3_8_1) (fun _ => v2_3_9_0) (fun _ => v1_4_9_1) (by decide)
theorem v2_3_10_0 : Floor4 α 2 3 10 0 289 :=
  floor4_step 2 3 10 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_10_0) (fun _ => v2_3_9_0) (fun _ => floor_zero _) (fun _ => v1_4_10_0) (by decide)
theorem v2_4_0_9 : Floor4 α 2 4 0 9 289 :=
  floor4_step 2 4 0 9 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_9) (fun _ => floor_zero _) (fun _ => v2_4_0_8) (fun _ => v1_5_0_9) (by decide)
theorem v2_4_1_8 : Floor4 α 2 4 1 8 220 :=
  floor4_step 2 4 1 8 220 0 140 197 150 169 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_8) (fun _ => v2_4_0_8) (fun _ => v2_4_1_7) (fun _ => v1_5_1_8) (by decide)
theorem v2_4_2_7 : Floor4 α 2 4 2 7 198 :=
  floor4_step 2 4 2 7 198 0 121 150 140 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_7) (fun _ => v2_4_1_7) (fun _ => v2_4_2_6) (fun _ => v1_5_2_7) (by decide)
theorem v2_4_3_6 : Floor4 α 2 4 3 6 194 :=
  floor4_step 2 4 3 6 194 0 117 140 142 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_6) (fun _ => v2_4_2_6) (fun _ => v2_4_3_5) (fun _ => v1_5_3_6) (by decide)
theorem v2_4_4_5 : Floor4 α 2 4 4 5 196 :=
  floor4_step 2 4 4 5 196 0 118 142 144 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_5) (fun _ => v2_4_3_5) (fun _ => v2_4_4_4) (fun _ => v1_5_4_5) (by decide)
theorem v2_4_5_4 : Floor4 α 2 4 5 4 196 :=
  floor4_step 2 4 5 4 196 0 118 144 142 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_4) (fun _ => v2_4_4_4) (fun _ => v2_4_5_3) (fun _ => v1_5_5_4) (by decide)
theorem v2_4_6_3 : Floor4 α 2 4 6 3 194 :=
  floor4_step 2 4 6 3 194 0 117 142 140 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_6_3) (fun _ => v2_4_5_3) (fun _ => v2_4_6_2) (fun _ => v1_5_6_3) (by decide)
theorem v2_4_7_2 : Floor4 α 2 4 7 2 198 :=
  floor4_step 2 4 7 2 198 0 121 140 150 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_7_2) (fun _ => v2_4_6_2) (fun _ => v2_4_7_1) (fun _ => v1_5_7_2) (by decide)
theorem v2_4_8_1 : Floor4 α 2 4 8 1 220 :=
  floor4_step 2 4 8 1 220 0 140 150 197 169 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_8_1) (fun _ => v2_4_7_1) (fun _ => v2_4_8_0) (fun _ => v1_5_8_1) (by decide)
theorem v2_4_9_0 : Floor4 α 2 4 9 0 289 :=
  floor4_step 2 4 9 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_9_0) (fun _ => v2_4_8_0) (fun _ => floor_zero _) (fun _ => v1_5_9_0) (by decide)
theorem v2_5_0_8 : Floor4 α 2 5 0 8 289 :=
  floor4_step 2 5 0 8 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_8) (fun _ => floor_zero _) (fun _ => v2_5_0_7) (fun _ => v1_6_0_8) (by decide)
theorem v2_5_1_7 : Floor4 α 2 5 1 7 234 :=
  floor4_step 2 5 1 7 234 0 150 197 163 180 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_7) (fun _ => v2_5_0_7) (fun _ => v2_5_1_6) (fun _ => v1_6_1_7) (by decide)
theorem v2_5_2_6 : Floor4 α 2 5 2 6 224 :=
  floor4_step 2 5 2 6 224 0 140 163 162 171 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_6) (fun _ => v2_5_1_6) (fun _ => v2_5_2_5) (fun _ => v1_6_2_6) (by decide)
theorem v2_5_3_5 : Floor4 α 2 5 3 5 227 :=
  floor4_step 2 5 3 5 227 0 142 162 166 172 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_5) (fun _ => v2_5_2_5) (fun _ => v2_5_3_4) (fun _ => v1_6_3_5) (by decide)
theorem v2_5_4_4 : Floor4 α 2 5 4 4 229 :=
  floor4_step 2 5 4 4 229 0 144 166 166 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_4) (fun _ => v2_5_3_4) (fun _ => v2_5_4_3) (fun _ => v1_6_4_4) (by decide)
theorem v2_5_5_3 : Floor4 α 2 5 5 3 227 :=
  floor4_step 2 5 5 3 227 0 142 166 162 172 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_3) (fun _ => v2_5_4_3) (fun _ => v2_5_5_2) (fun _ => v1_6_5_3) (by decide)
theorem v2_5_6_2 : Floor4 α 2 5 6 2 224 :=
  floor4_step 2 5 6 2 224 0 140 162 163 171 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_6_2) (fun _ => v2_5_5_2) (fun _ => v2_5_6_1) (fun _ => v1_6_6_2) (by decide)
theorem v2_5_7_1 : Floor4 α 2 5 7 1 234 :=
  floor4_step 2 5 7 1 234 0 150 163 197 180 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_7_1) (fun _ => v2_5_6_1) (fun _ => v2_5_7_0) (fun _ => v1_6_7_1) (by decide)
theorem v2_5_8_0 : Floor4 α 2 5 8 0 289 :=
  floor4_step 2 5 8 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_8_0) (fun _ => v2_5_7_0) (fun _ => floor_zero _) (fun _ => v1_6_8_0) (by decide)
theorem v2_6_0_7 : Floor4 α 2 6 0 7 289 :=
  floor4_step 2 6 0 7 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_7) (fun _ => floor_zero _) (fun _ => v2_6_0_6) (fun _ => v1_7_0_7) (by decide)
theorem v2_6_1_6 : Floor4 α 2 6 1 6 251 :=
  floor4_step 2 6 1 6 251 0 163 197 176 193 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_6) (fun _ => v2_6_0_6) (fun _ => v2_6_1_5) (fun _ => v1_7_1_6) (by decide)
theorem v2_6_2_5 : Floor4 α 2 6 2 5 250 :=
  floor4_step 2 6 2 5 250 0 162 176 181 192 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_5) (fun _ => v2_6_1_5) (fun _ => v2_6_2_4) (fun _ => v1_7_2_5) (by decide)
theorem v2_6_3_4 : Floor4 α 2 6 3 4 255 :=
  floor4_step 2 6 3 4 255 0 166 181 184 196 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_4) (fun _ => v2_6_2_4) (fun _ => v2_6_3_3) (fun _ => v1_7_3_4) (by decide)
theorem v2_6_4_3 : Floor4 α 2 6 4 3 255 :=
  floor4_step 2 6 4 3 255 0 166 184 181 196 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_4_3) (fun _ => v2_6_3_3) (fun _ => v2_6_4_2) (fun _ => v1_7_4_3) (by decide)
theorem v2_6_5_2 : Floor4 α 2 6 5 2 250 :=
  floor4_step 2 6 5 2 250 0 162 181 176 192 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_5_2) (fun _ => v2_6_4_2) (fun _ => v2_6_5_1) (fun _ => v1_7_5_2) (by decide)
theorem v2_6_6_1 : Floor4 α 2 6 6 1 251 :=
  floor4_step 2 6 6 1 251 0 163 176 197 193 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_6_1) (fun _ => v2_6_5_1) (fun _ => v2_6_6_0) (fun _ => v1_7_6_1) (by decide)
theorem v2_6_7_0 : Floor4 α 2 6 7 0 289 :=
  floor4_step 2 6 7 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_7_0) (fun _ => v2_6_6_0) (fun _ => floor_zero _) (fun _ => v1_7_7_0) (by decide)
theorem v2_7_0_6 : Floor4 α 2 7 0 6 289 :=
  floor4_step 2 7 0 6 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_6) (fun _ => floor_zero _) (fun _ => v2_7_0_5) (fun _ => v1_8_0_6) (by decide)
theorem v2_7_1_5 : Floor4 α 2 7 1 5 266 :=
  floor4_step 2 7 1 5 266 0 176 197 187 205 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_5) (fun _ => v2_7_0_5) (fun _ => v2_7_1_4) (fun _ => v1_8_1_5) (by decide)
theorem v2_7_2_4 : Floor4 α 2 7 2 4 272 :=
  floor4_step 2 7 2 4 272 0 181 187 193 210 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_2_4) (fun _ => v2_7_1_4) (fun _ => v2_7_2_3) (fun _ => v1_8_2_4) (by decide)
theorem v2_7_3_3 : Floor4 α 2 7 3 3 275 :=
  floor4_step 2 7 3 3 275 0 184 193 193 212 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_3_3) (fun _ => v2_7_2_3) (fun _ => v2_7_3_2) (fun _ => v1_8_3_3) (by decide)
theorem v2_7_4_2 : Floor4 α 2 7 4 2 272 :=
  floor4_step 2 7 4 2 272 0 181 193 187 210 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_4_2) (fun _ => v2_7_3_2) (fun _ => v2_7_4_1) (fun _ => v1_8_4_2) (by decide)
theorem v2_7_5_1 : Floor4 α 2 7 5 1 266 :=
  floor4_step 2 7 5 1 266 0 176 187 197 205 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_5_1) (fun _ => v2_7_4_1) (fun _ => v2_7_5_0) (fun _ => v1_8_5_1) (by decide)
theorem v2_7_6_0 : Floor4 α 2 7 6 0 289 :=
  floor4_step 2 7 6 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_6_0) (fun _ => v2_7_5_0) (fun _ => floor_zero _) (fun _ => v1_8_6_0) (by decide)
theorem v2_8_0_5 : Floor4 α 2 8 0 5 289 :=
  floor4_step 2 8 0 5 289 0 197 0 197 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_5) (fun _ => floor_zero _) (fun _ => v2_8_0_4) (fun _ => v1_9_0_5) (by decide)
theorem v2_8_1_4 : Floor4 α 2 8 1 4 278 :=
  floor4_step 2 8 1 4 278 0 187 197 194 216 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_1_4) (fun _ => v2_8_0_4) (fun _ => v2_8_1_3) (fun _ => v1_9_1_4) (by decide)
theorem v2_8_2_3 : Floor4 α 2 8 2 3 284 :=
  floor4_step 2 8 2 3 284 0 193 194 197 220 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_2_3) (fun _ => v2_8_1_3) (fun _ => v2_8_2_2) (fun _ => v1_9_2_3) (by decide)
theorem v2_8_3_2 : Floor4 α 2 8 3 2 284 :=
  floor4_step 2 8 3 2 284 0 193 197 194 220 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_3_2) (fun _ => v2_8_2_2) (fun _ => v2_8_3_1) (fun _ => v1_9_3_2) (by decide)
theorem v2_8_4_1 : Floor4 α 2 8 4 1 278 :=
  floor4_step 2 8 4 1 278 0 187 194 197 216 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_4_1) (fun _ => v2_8_3_1) (fun _ => v2_8_4_0) (fun _ => v1_9_4_1) (by decide)
theorem v2_8_5_0 : Floor4 α 2 8 5 0 289 :=
  floor4_step 2 8 5 0 289 0 197 197 0 224 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_5_0) (fun _ => v2_8_4_0) (fun _ => floor_zero _) (fun _ => v1_9_5_0) (by decide)
theorem v3_0_0_11 : Floor4 α 3 0 0 11 255 :=
  floor4_step 3 0 0 11 255 0 0 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_10) (fun _ => v2_1_0_11) (by decide)
theorem v3_0_1_10 : Floor4 α 3 0 1 10 170 :=
  floor4_step 3 0 1 10 170 0 0 170 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_10) (fun _ => v3_0_1_9) (fun _ => v2_1_1_10) (by decide)
theorem v3_0_2_9 : Floor4 α 3 0 2 9 132 :=
  floor4_step 3 0 2 9 132 0 0 108 84 102 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_9) (fun _ => v3_0_2_8) (fun _ => v2_1_2_9) (by decide)
theorem v3_0_3_8 : Floor4 α 3 0 3 8 117 :=
  floor4_step 3 0 3 8 117 0 0 84 77 89 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_8) (fun _ => v3_0_3_7) (fun _ => v2_1_3_8) (by decide)
theorem v3_0_4_7 : Floor4 α 3 0 4 7 112 :=
  floor4_step 3 0 4 7 112 0 0 77 75 84 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_7) (fun _ => v3_0_4_6) (fun _ => v2_1_4_7) (by decide)
theorem v3_0_5_6 : Floor4 α 3 0 5 6 111 :=
  floor4_step 3 0 5 6 111 0 0 75 75 83 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_6) (fun _ => v3_0_5_5) (fun _ => v2_1_5_6) (by decide)
theorem v3_0_6_5 : Floor4 α 3 0 6 5 111 :=
  floor4_step 3 0 6 5 111 0 0 75 75 83 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_5) (fun _ => v3_0_6_4) (fun _ => v2_1_6_5) (by decide)
theorem v3_0_7_4 : Floor4 α 3 0 7 4 112 :=
  floor4_step 3 0 7 4 112 0 0 75 77 84 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_4) (fun _ => v3_0_7_3) (fun _ => v2_1_7_4) (by decide)
theorem v3_0_8_3 : Floor4 α 3 0 8 3 117 :=
  floor4_step 3 0 8 3 117 0 0 77 84 89 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_3) (fun _ => v3_0_8_2) (fun _ => v2_1_8_3) (by decide)
theorem v3_0_9_2 : Floor4 α 3 0 9 2 132 :=
  floor4_step 3 0 9 2 132 0 0 84 108 102 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_2) (fun _ => v3_0_9_1) (fun _ => v2_1_9_2) (by decide)
theorem v3_0_10_1 : Floor4 α 3 0 10 1 170 :=
  floor4_step 3 0 10 1 170 0 0 108 170 130 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_9_1) (fun _ => v3_0_10_0) (fun _ => v2_1_10_1) (by decide)
theorem v3_0_11_0 : Floor4 α 3 0 11 0 255 :=
  floor4_step 3 0 11 0 255 0 0 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_10_0) (fun _ => floor_zero _) (fun _ => v2_1_11_0) (by decide)
theorem v3_1_0_10 : Floor4 α 3 1 0 10 255 :=
  floor4_step 3 1 0 10 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_10) (fun _ => floor_zero _) (fun _ => v3_1_0_9) (fun _ => v2_2_0_10) (by decide)
theorem v3_1_1_9 : Floor4 α 3 1 1 9 174 :=
  floor4_step 3 1 1 9 174 0 108 170 112 132 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_9) (fun _ => v3_1_0_9) (fun _ => v3_1_1_8) (fun _ => v2_2_1_9) (by decide)
theorem v3_1_2_8 : Floor4 α 3 1 2 8 142 :=
  floor4_step 3 1 2 8 142 0 84 112 93 107 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_8) (fun _ => v3_1_1_8) (fun _ => v3_1_2_7) (fun _ => v2_2_2_8) (by decide)
theorem v3_1_3_7 : Floor4 α 3 1 3 7 132 :=
  floor4_step 3 1 3 7 132 0 77 93 90 99 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_7) (fun _ => v3_1_2_7) (fun _ => v3_1_3_6) (fun _ => v2_2_3_7) (by decide)
theorem v3_1_4_6 : Floor4 α 3 1 4 6 131 :=
  floor4_step 3 1 4 6 131 0 75 90 91 97 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_6) (fun _ => v3_1_3_6) (fun _ => v3_1_4_5) (fun _ => v2_2_4_6) (by decide)
theorem v3_1_5_5 : Floor4 α 3 1 5 5 131 :=
  floor4_step 3 1 5 5 131 0 75 91 91 97 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_5) (fun _ => v3_1_4_5) (fun _ => v3_1_5_4) (fun _ => v2_2_5_5) (by decide)
theorem v3_1_6_4 : Floor4 α 3 1 6 4 131 :=
  floor4_step 3 1 6 4 131 0 75 91 90 97 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_4) (fun _ => v3_1_5_4) (fun _ => v3_1_6_3) (fun _ => v2_2_6_4) (by decide)
theorem v3_1_7_3 : Floor4 α 3 1 7 3 132 :=
  floor4_step 3 1 7 3 132 0 77 90 93 99 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_3) (fun _ => v3_1_6_3) (fun _ => v3_1_7_2) (fun _ => v2_2_7_3) (by decide)
theorem v3_1_8_2 : Floor4 α 3 1 8 2 142 :=
  floor4_step 3 1 8 2 142 0 84 93 112 107 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_8_2) (fun _ => v3_1_7_2) (fun _ => v3_1_8_1) (fun _ => v2_2_8_2) (by decide)
theorem v3_1_9_1 : Floor4 α 3 1 9 1 174 :=
  floor4_step 3 1 9 1 174 0 108 112 170 132 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_9_1) (fun _ => v3_1_8_1) (fun _ => v3_1_9_0) (fun _ => v2_2_9_1) (by decide)
theorem v3_1_10_0 : Floor4 α 3 1 10 0 255 :=
  floor4_step 3 1 10 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_10_0) (fun _ => v3_1_9_0) (fun _ => floor_zero _) (fun _ => v2_2_10_0) (by decide)
theorem v3_2_0_9 : Floor4 α 3 2 0 9 255 :=
  floor4_step 3 2 0 9 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_9) (fun _ => floor_zero _) (fun _ => v3_2_0_8) (fun _ => v2_3_0_9) (by decide)
theorem v3_2_1_8 : Floor4 α 3 2 1 8 185 :=
  floor4_step 3 2 1 8 185 0 112 170 122 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_8) (fun _ => v3_2_0_8) (fun _ => v3_2_1_7) (fun _ => v2_3_1_8) (by decide)
theorem v3_2_2_7 : Floor4 α 3 2 2 7 162 :=
  floor4_step 3 2 2 7 162 0 93 122 111 121 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_7) (fun _ => v3_2_1_7) (fun _ => v3_2_2_6) (fun _ => v2_3_2_7) (by decide)
theorem v3_2_3_6 : Floor4 α 3 2 3 6 158 :=
  floor4_step 3 2 3 6 158 0 90 111 112 117 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_6) (fun _ => v3_2_2_6) (fun _ => v3_2_3_5) (fun _ => v2_3_3_6) (by decide)
theorem v3_2_4_5 : Floor4 α 3 2 4 5 160 :=
  floor4_step 3 2 4 5 160 0 91 112 115 118 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_5) (fun _ => v3_2_3_5) (fun _ => v3_2_4_4) (fun _ => v2_3_4_5) (by decide)
theorem v3_2_5_4 : Floor4 α 3 2 5 4 160 :=
  floor4_step 3 2 5 4 160 0 91 115 112 118 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_4) (fun _ => v3_2_4_4) (fun _ => v3_2_5_3) (fun _ => v2_3_5_4) (by decide)
theorem v3_2_6_3 : Floor4 α 3 2 6 3 158 :=
  floor4_step 3 2 6 3 158 0 90 112 111 117 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_3) (fun _ => v3_2_5_3) (fun _ => v3_2_6_2) (fun _ => v2_3_6_3) (by decide)
theorem v3_2_7_2 : Floor4 α 3 2 7 2 162 :=
  floor4_step 3 2 7 2 162 0 93 111 122 121 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_7_2) (fun _ => v3_2_6_2) (fun _ => v3_2_7_1) (fun _ => v2_3_7_2) (by decide)
theorem v3_2_8_1 : Floor4 α 3 2 8 1 185 :=
  floor4_step 3 2 8 1 185 0 112 122 170 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_8_1) (fun _ => v3_2_7_1) (fun _ => v3_2_8_0) (fun _ => v2_3_8_1) (by decide)
theorem v3_2_9_0 : Floor4 α 3 2 9 0 255 :=
  floor4_step 3 2 9 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_9_0) (fun _ => v3_2_8_0) (fun _ => floor_zero _) (fun _ => v2_3_9_0) (by decide)
theorem v3_3_0_8 : Floor4 α 3 3 0 8 255 :=
  floor4_step 3 3 0 8 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_8) (fun _ => floor_zero _) (fun _ => v3_3_0_7) (fun _ => v2_4_0_8) (by decide)
theorem v3_3_1_7 : Floor4 α 3 3 1 7 198 :=
  floor4_step 3 3 1 7 198 0 122 170 134 150 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_7) (fun _ => v3_3_0_7) (fun _ => v3_3_1_6) (fun _ => v2_4_1_7) (by decide)
theorem v3_3_2_6 : Floor4 α 3 3 2 6 187 :=
  floor4_step 3 3 2 6 187 0 111 134 132 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_6) (fun _ => v3_3_1_6) (fun _ => v3_3_2_5) (fun _ => v2_4_2_6) (by decide)
theorem v3_3_3_5 : Floor4 α 3 3 3 5 190 :=
  floor4_step 3 3 3 5 190 0 112 132 137 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_5) (fun _ => v3_3_2_5) (fun _ => v3_3_3_4) (fun _ => v2_4_3_5) (by decide)
theorem v3_3_4_4 : Floor4 α 3 3 4 4 193 :=
  floor4_step 3 3 4 4 193 0 115 137 137 144 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_4) (fun _ => v3_3_3_4) (fun _ => v3_3_4_3) (fun _ => v2_4_4_4) (by decide)
theorem v3_3_5_3 : Floor4 α 3 3 5 3 190 :=
  floor4_step 3 3 5 3 190 0 112 137 132 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_5_3) (fun _ => v3_3_4_3) (fun _ => v3_3_5_2) (fun _ => v2_4_5_3) (by decide)
theorem v3_3_6_2 : Floor4 α 3 3 6 2 187 :=
  floor4_step 3 3 6 2 187 0 111 132 134 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_6_2) (fun _ => v3_3_5_2) (fun _ => v3_3_6_1) (fun _ => v2_4_6_2) (by decide)
theorem v3_3_7_1 : Floor4 α 3 3 7 1 198 :=
  floor4_step 3 3 7 1 198 0 122 134 170 150 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_7_1) (fun _ => v3_3_6_1) (fun _ => v3_3_7_0) (fun _ => v2_4_7_1) (by decide)
theorem v3_3_8_0 : Floor4 α 3 3 8 0 255 :=
  floor4_step 3 3 8 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_8_0) (fun _ => v3_3_7_0) (fun _ => floor_zero _) (fun _ => v2_4_8_0) (by decide)
theorem v3_4_0_7 : Floor4 α 3 4 0 7 255 :=
  floor4_step 3 4 0 7 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_7) (fun _ => floor_zero _) (fun _ => v3_4_0_6) (fun _ => v2_5_0_7) (by decide)
theorem v3_4_1_6 : Floor4 α 3 4 1 6 214 :=
  floor4_step 3 4 1 6 214 0 134 170 147 163 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_6) (fun _ => v3_4_0_6) (fun _ => v3_4_1_5) (fun _ => v2_5_1_6) (by decide)
theorem v3_4_2_5 : Floor4 α 3 4 2 5 213 :=
  floor4_step 3 4 2 5 213 0 132 147 152 162 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_5) (fun _ => v3_4_1_5) (fun _ => v3_4_2_4) (fun _ => v2_5_2_5) (by decide)
theorem v3_4_3_4 : Floor4 α 3 4 3 4 219 :=
  floor4_step 3 4 3 4 219 0 137 152 155 166 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_4) (fun _ => v3_4_2_4) (fun _ => v3_4_3_3) (fun _ => v2_5_3_4) (by decide)
theorem v3_4_4_3 : Floor4 α 3 4 4 3 219 :=
  floor4_step 3 4 4 3 219 0 137 155 152 166 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_4_3) (fun _ => v3_4_3_3) (fun _ => v3_4_4_2) (fun _ => v2_5_4_3) (by decide)
theorem v3_4_5_2 : Floor4 α 3 4 5 2 213 :=
  floor4_step 3 4 5 2 213 0 132 152 147 162 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_5_2) (fun _ => v3_4_4_2) (fun _ => v3_4_5_1) (fun _ => v2_5_5_2) (by decide)
theorem v3_4_6_1 : Floor4 α 3 4 6 1 214 :=
  floor4_step 3 4 6 1 214 0 134 147 170 163 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_6_1) (fun _ => v3_4_5_1) (fun _ => v3_4_6_0) (fun _ => v2_5_6_1) (by decide)
theorem v3_4_7_0 : Floor4 α 3 4 7 0 255 :=
  floor4_step 3 4 7 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_7_0) (fun _ => v3_4_6_0) (fun _ => floor_zero _) (fun _ => v2_5_7_0) (by decide)
theorem v3_5_0_6 : Floor4 α 3 5 0 6 255 :=
  floor4_step 3 5 0 6 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_6) (fun _ => floor_zero _) (fun _ => v3_5_0_5) (fun _ => v2_6_0_6) (by decide)
theorem v3_5_1_5 : Floor4 α 3 5 1 5 230 :=
  floor4_step 3 5 1 5 230 0 147 170 158 176 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_5) (fun _ => v3_5_0_5) (fun _ => v3_5_1_4) (fun _ => v2_6_1_5) (by decide)
theorem v3_5_2_4 : Floor4 α 3 5 2 4 236 :=
  floor4_step 3 5 2 4 236 0 152 158 165 181 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_4) (fun _ => v3_5_1_4) (fun _ => v3_5_2_3) (fun _ => v2_6_2_4) (by decide)
theorem v3_5_3_3 : Floor4 α 3 5 3 3 240 :=
  floor4_step 3 5 3 3 240 0 155 165 165 184 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_3) (fun _ => v3_5_2_3) (fun _ => v3_5_3_2) (fun _ => v2_6_3_3) (by decide)
theorem v3_5_4_2 : Floor4 α 3 5 4 2 236 :=
  floor4_step 3 5 4 2 236 0 152 165 158 181 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_4_2) (fun _ => v3_5_3_2) (fun _ => v3_5_4_1) (fun _ => v2_6_4_2) (by decide)
theorem v3_5_5_1 : Floor4 α 3 5 5 1 230 :=
  floor4_step 3 5 5 1 230 0 147 158 170 176 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_5_1) (fun _ => v3_5_4_1) (fun _ => v3_5_5_0) (fun _ => v2_6_5_1) (by decide)
theorem v3_5_6_0 : Floor4 α 3 5 6 0 255 :=
  floor4_step 3 5 6 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_6_0) (fun _ => v3_5_5_0) (fun _ => floor_zero _) (fun _ => v2_6_6_0) (by decide)
theorem v3_6_0_5 : Floor4 α 3 6 0 5 255 :=
  floor4_step 3 6 0 5 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_5) (fun _ => floor_zero _) (fun _ => v3_6_0_4) (fun _ => v2_7_0_5) (by decide)
theorem v3_6_1_4 : Floor4 α 3 6 1 4 242 :=
  floor4_step 3 6 1 4 242 0 158 170 166 187 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_4) (fun _ => v3_6_0_4) (fun _ => v3_6_1_3) (fun _ => v2_7_1_4) (by decide)
theorem v3_6_2_3 : Floor4 α 3 6 2 3 250 :=
  floor4_step 3 6 2 3 250 0 165 166 170 193 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_2_3) (fun _ => v3_6_1_3) (fun _ => v3_6_2_2) (fun _ => v2_7_2_3) (by decide)
theorem v3_6_3_2 : Floor4 α 3 6 3 2 250 :=
  floor4_step 3 6 3 2 250 0 165 170 166 193 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_3_2) (fun _ => v3_6_2_2) (fun _ => v3_6_3_1) (fun _ => v2_7_3_2) (by decide)
theorem v3_6_4_1 : Floor4 α 3 6 4 1 242 :=
  floor4_step 3 6 4 1 242 0 158 166 170 187 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_4_1) (fun _ => v3_6_3_1) (fun _ => v3_6_4_0) (fun _ => v2_7_4_1) (by decide)
theorem v3_6_5_0 : Floor4 α 3 6 5 0 255 :=
  floor4_step 3 6 5 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_5_0) (fun _ => v3_6_4_0) (fun _ => floor_zero _) (fun _ => v2_7_5_0) (by decide)
theorem v3_7_0_4 : Floor4 α 3 7 0 4 255 :=
  floor4_step 3 7 0 4 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_0_4) (fun _ => floor_zero _) (fun _ => v3_7_0_3) (fun _ => v2_8_0_4) (by decide)
theorem v3_7_1_3 : Floor4 α 3 7 1 3 251 :=
  floor4_step 3 7 1 3 251 0 166 170 170 194 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_1_3) (fun _ => v3_7_0_3) (fun _ => v3_7_1_2) (fun _ => v2_8_1_3) (by decide)
theorem v3_7_2_2 : Floor4 α 3 7 2 2 255 :=
  floor4_step 3 7 2 2 255 0 170 170 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_2_2) (fun _ => v3_7_1_2) (fun _ => v3_7_2_1) (fun _ => v2_8_2_2) (by decide)
theorem v3_7_3_1 : Floor4 α 3 7 3 1 251 :=
  floor4_step 3 7 3 1 251 0 166 170 170 194 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_3_1) (fun _ => v3_7_2_1) (fun _ => v3_7_3_0) (fun _ => v2_8_3_1) (by decide)
theorem v3_7_4_0 : Floor4 α 3 7 4 0 255 :=
  floor4_step 3 7 4 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_4_0) (fun _ => v3_7_3_0) (fun _ => floor_zero _) (fun _ => v2_8_4_0) (by decide)
theorem v3_8_0_3 : Floor4 α 3 8 0 3 255 :=
  floor4_step 3 8 0 3 255 0 170 0 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_0_3) (fun _ => floor_zero _) (fun _ => v3_8_0_2) (fun _ => v2_9_0_3) (by decide)
theorem v3_8_1_2 : Floor4 α 3 8 1 2 255 :=
  floor4_step 3 8 1 2 255 0 170 170 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_1_2) (fun _ => v3_8_0_2) (fun _ => v3_8_1_1) (fun _ => v2_9_1_2) (by decide)
theorem v3_8_2_1 : Floor4 α 3 8 2 1 255 :=
  floor4_step 3 8 2 1 255 0 170 170 170 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_2_1) (fun _ => v3_8_1_1) (fun _ => v3_8_2_0) (fun _ => v2_9_2_1) (by decide)
theorem v3_8_3_0 : Floor4 α 3 8 3 0 255 :=
  floor4_step 3 8 3 0 255 0 170 170 0 197 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_3_0) (fun _ => v3_8_2_0) (fun _ => floor_zero _) (fun _ => v2_9_3_0) (by decide)
theorem v4_0_0_9 : Floor4 α 4 0 0 9 220 :=
  floor4_step 4 0 0 9 220 0 0 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_8) (fun _ => v3_1_0_9) (by decide)
theorem v4_0_1_8 : Floor4 α 4 0 1 8 150 :=
  floor4_step 4 0 1 8 150 0 0 142 95 112 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_8) (fun _ => v4_0_1_7) (fun _ => v3_1_1_8) (by decide)
theorem v4_0_2_7 : Floor4 α 4 0 2 7 127 :=
  floor4_step 4 0 2 7 127 0 0 95 83 93 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_7) (fun _ => v4_0_2_6) (fun _ => v3_1_2_7) (by decide)
theorem v4_0_3_6 : Floor4 α 4 0 3 6 124 :=
  floor4_step 4 0 3 6 124 0 0 83 85 90 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_6) (fun _ => v4_0_3_5) (fun _ => v3_1_3_6) (by decide)
theorem v4_0_4_5 : Floor4 α 4 0 4 5 126 :=
  floor4_step 4 0 4 5 126 0 0 85 88 91 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_5) (fun _ => v4_0_4_4) (fun _ => v3_1_4_5) (by decide)
theorem v4_0_5_4 : Floor4 α 4 0 5 4 126 :=
  floor4_step 4 0 5 4 126 0 0 88 85 91 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_4) (fun _ => v4_0_5_3) (fun _ => v3_1_5_4) (by decide)
theorem v4_0_6_3 : Floor4 α 4 0 6 3 124 :=
  floor4_step 4 0 6 3 124 0 0 85 83 90 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_3) (fun _ => v4_0_6_2) (fun _ => v3_1_6_3) (by decide)
theorem v4_0_7_2 : Floor4 α 4 0 7 2 127 :=
  floor4_step 4 0 7 2 127 0 0 83 95 93 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_2) (fun _ => v4_0_7_1) (fun _ => v3_1_7_2) (by decide)
theorem v4_0_8_1 : Floor4 α 4 0 8 1 150 :=
  floor4_step 4 0 8 1 150 0 0 95 142 112 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_7_1) (fun _ => v4_0_8_0) (fun _ => v3_1_8_1) (by decide)
theorem v4_0_9_0 : Floor4 α 4 0 9 0 220 :=
  floor4_step 4 0 9 0 220 0 0 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_8_0) (fun _ => floor_zero _) (fun _ => v3_1_9_0) (by decide)
theorem v4_1_0_8 : Floor4 α 4 1 0 8 220 :=
  floor4_step 4 1 0 8 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_8) (fun _ => floor_zero _) (fun _ => v4_1_0_7) (fun _ => v3_2_0_8) (by decide)
theorem v4_1_1_7 : Floor4 α 4 1 1 7 164 :=
  floor4_step 4 1 1 7 164 0 95 142 107 122 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_7) (fun _ => v4_1_0_7) (fun _ => v4_1_1_6) (fun _ => v3_2_1_7) (by decide)
theorem v4_1_2_6 : Floor4 α 4 1 2 6 151 :=
  floor4_step 4 1 2 6 151 0 83 107 103 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_6) (fun _ => v4_1_1_6) (fun _ => v4_1_2_5) (fun _ => v3_2_2_6) (by decide)
theorem v4_1_3_5 : Floor4 α 4 1 3 5 153 :=
  floor4_step 4 1 3 5 153 0 85 103 109 112 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_5) (fun _ => v4_1_2_5) (fun _ => v4_1_3_4) (fun _ => v3_2_3_5) (by decide)
theorem v4_1_4_4 : Floor4 α 4 1 4 4 157 :=
  floor4_step 4 1 4 4 157 0 88 109 109 115 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_4) (fun _ => v4_1_3_4) (fun _ => v4_1_4_3) (fun _ => v3_2_4_4) (by decide)
theorem v4_1_5_3 : Floor4 α 4 1 5 3 153 :=
  floor4_step 4 1 5 3 153 0 85 109 103 112 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_3) (fun _ => v4_1_4_3) (fun _ => v4_1_5_2) (fun _ => v3_2_5_3) (by decide)
theorem v4_1_6_2 : Floor4 α 4 1 6 2 151 :=
  floor4_step 4 1 6 2 151 0 83 103 107 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_6_2) (fun _ => v4_1_5_2) (fun _ => v4_1_6_1) (fun _ => v3_2_6_2) (by decide)
theorem v4_1_7_1 : Floor4 α 4 1 7 1 164 :=
  floor4_step 4 1 7 1 164 0 95 107 142 122 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_7_1) (fun _ => v4_1_6_1) (fun _ => v4_1_7_0) (fun _ => v3_2_7_1) (by decide)
theorem v4_1_8_0 : Floor4 α 4 1 8 0 220 :=
  floor4_step 4 1 8 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_8_0) (fun _ => v4_1_7_0) (fun _ => floor_zero _) (fun _ => v3_2_8_0) (by decide)
theorem v4_2_0_7 : Floor4 α 4 2 0 7 220 :=
  floor4_step 4 2 0 7 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_7) (fun _ => floor_zero _) (fun _ => v4_2_0_6) (fun _ => v3_3_0_7) (by decide)
theorem v4_2_1_6 : Floor4 α 4 2 1 6 179 :=
  floor4_step 4 2 1 6 179 0 107 142 120 134 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_6) (fun _ => v4_2_0_6) (fun _ => v4_2_1_5) (fun _ => v3_3_1_6) (by decide)
theorem v4_2_2_5 : Floor4 α 4 2 2 5 177 :=
  floor4_step 4 2 2 5 177 0 103 120 123 132 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_5) (fun _ => v4_2_1_5) (fun _ => v4_2_2_4) (fun _ => v3_3_2_5) (by decide)
theorem v4_2_3_4 : Floor4 α 4 2 3 4 183 :=
  floor4_step 4 2 3 4 183 0 109 123 126 137 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_4) (fun _ => v4_2_2_4) (fun _ => v4_2_3_3) (fun _ => v3_3_3_4) (by decide)
theorem v4_2_4_3 : Floor4 α 4 2 4 3 183 :=
  floor4_step 4 2 4 3 183 0 109 126 123 137 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_3) (fun _ => v4_2_3_3) (fun _ => v4_2_4_2) (fun _ => v3_3_4_3) (by decide)
theorem v4_2_5_2 : Floor4 α 4 2 5 2 177 :=
  floor4_step 4 2 5 2 177 0 103 123 120 132 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_5_2) (fun _ => v4_2_4_2) (fun _ => v4_2_5_1) (fun _ => v3_3_5_2) (by decide)
theorem v4_2_6_1 : Floor4 α 4 2 6 1 179 :=
  floor4_step 4 2 6 1 179 0 107 120 142 134 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_6_1) (fun _ => v4_2_5_1) (fun _ => v4_2_6_0) (fun _ => v3_3_6_1) (by decide)
theorem v4_2_7_0 : Floor4 α 4 2 7 0 220 :=
  floor4_step 4 2 7 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_7_0) (fun _ => v4_2_6_0) (fun _ => floor_zero _) (fun _ => v3_3_7_0) (by decide)
theorem v4_3_0_6 : Floor4 α 4 3 0 6 220 :=
  floor4_step 4 3 0 6 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_6) (fun _ => floor_zero _) (fun _ => v4_3_0_5) (fun _ => v3_4_0_6) (by decide)
theorem v4_3_1_5 : Floor4 α 4 3 1 5 195 :=
  floor4_step 4 3 1 5 195 0 120 142 131 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_5) (fun _ => v4_3_0_5) (fun _ => v4_3_1_4) (fun _ => v3_4_1_5) (by decide)
theorem v4_3_2_4 : Floor4 α 4 3 2 4 200 :=
  floor4_step 4 3 2 4 200 0 123 131 136 152 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_4) (fun _ => v4_3_1_4) (fun _ => v4_3_2_3) (fun _ => v3_4_2_4) (by decide)
theorem v4_3_3_3 : Floor4 α 4 3 3 3 203 :=
  floor4_step 4 3 3 3 203 0 126 136 136 155 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_3_3) (fun _ => v4_3_2_3) (fun _ => v4_3_3_2) (fun _ => v3_4_3_3) (by decide)
theorem v4_3_4_2 : Floor4 α 4 3 4 2 200 :=
  floor4_step 4 3 4 2 200 0 123 136 131 152 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_4_2) (fun _ => v4_3_3_2) (fun _ => v4_3_4_1) (fun _ => v3_4_4_2) (by decide)
theorem v4_3_5_1 : Floor4 α 4 3 5 1 195 :=
  floor4_step 4 3 5 1 195 0 120 131 142 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_5_1) (fun _ => v4_3_4_1) (fun _ => v4_3_5_0) (fun _ => v3_4_5_1) (by decide)
theorem v4_3_6_0 : Floor4 α 4 3 6 0 220 :=
  floor4_step 4 3 6 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_6_0) (fun _ => v4_3_5_0) (fun _ => floor_zero _) (fun _ => v3_4_6_0) (by decide)
theorem v4_4_0_5 : Floor4 α 4 4 0 5 220 :=
  floor4_step 4 4 0 5 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_5) (fun _ => floor_zero _) (fun _ => v4_4_0_4) (fun _ => v3_5_0_5) (by decide)
theorem v4_4_1_4 : Floor4 α 4 4 1 4 208 :=
  floor4_step 4 4 1 4 208 0 131 142 139 158 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_4) (fun _ => v4_4_0_4) (fun _ => v4_4_1_3) (fun _ => v3_5_1_4) (by decide)
theorem v4_4_2_3 : Floor4 α 4 4 2 3 214 :=
  floor4_step 4 4 2 3 214 0 136 139 142 165 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_2_3) (fun _ => v4_4_1_3) (fun _ => v4_4_2_2) (fun _ => v3_5_2_3) (by decide)
theorem v4_4_3_2 : Floor4 α 4 4 3 2 214 :=
  floor4_step 4 4 3 2 214 0 136 142 139 165 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_3_2) (fun _ => v4_4_2_2) (fun _ => v4_4_3_1) (fun _ => v3_5_3_2) (by decide)
theorem v4_4_4_1 : Floor4 α 4 4 4 1 208 :=
  floor4_step 4 4 4 1 208 0 131 139 142 158 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_4_1) (fun _ => v4_4_3_1) (fun _ => v4_4_4_0) (fun _ => v3_5_4_1) (by decide)
theorem v4_4_5_0 : Floor4 α 4 4 5 0 220 :=
  floor4_step 4 4 5 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_5_0) (fun _ => v4_4_4_0) (fun _ => floor_zero _) (fun _ => v3_5_5_0) (by decide)
theorem v4_5_0_4 : Floor4 α 4 5 0 4 220 :=
  floor4_step 4 5 0 4 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_4) (fun _ => floor_zero _) (fun _ => v4_5_0_3) (fun _ => v3_6_0_4) (by decide)
theorem v4_5_1_3 : Floor4 α 4 5 1 3 216 :=
  floor4_step 4 5 1 3 216 0 139 142 142 166 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_3) (fun _ => v4_5_0_3) (fun _ => v4_5_1_2) (fun _ => v3_6_1_3) (by decide)
theorem v4_5_2_2 : Floor4 α 4 5 2 2 220 :=
  floor4_step 4 5 2 2 220 0 142 142 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_2_2) (fun _ => v4_5_1_2) (fun _ => v4_5_2_1) (fun _ => v3_6_2_2) (by decide)
theorem v4_5_3_1 : Floor4 α 4 5 3 1 216 :=
  floor4_step 4 5 3 1 216 0 139 142 142 166 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_3_1) (fun _ => v4_5_2_1) (fun _ => v4_5_3_0) (fun _ => v3_6_3_1) (by decide)
theorem v4_5_4_0 : Floor4 α 4 5 4 0 220 :=
  floor4_step 4 5 4 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_4_0) (fun _ => v4_5_3_0) (fun _ => floor_zero _) (fun _ => v3_6_4_0) (by decide)
theorem v4_6_0_3 : Floor4 α 4 6 0 3 220 :=
  floor4_step 4 6 0 3 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_0_3) (fun _ => floor_zero _) (fun _ => v4_6_0_2) (fun _ => v3_7_0_3) (by decide)
theorem v4_6_1_2 : Floor4 α 4 6 1 2 220 :=
  floor4_step 4 6 1 2 220 0 142 142 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_1_2) (fun _ => v4_6_0_2) (fun _ => v4_6_1_1) (fun _ => v3_7_1_2) (by decide)
theorem v4_6_2_1 : Floor4 α 4 6 2 1 220 :=
  floor4_step 4 6 2 1 220 0 142 142 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_2_1) (fun _ => v4_6_1_1) (fun _ => v4_6_2_0) (fun _ => v3_7_2_1) (by decide)
theorem v4_6_3_0 : Floor4 α 4 6 3 0 220 :=
  floor4_step 4 6 3 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_3_0) (fun _ => v4_6_2_0) (fun _ => floor_zero _) (fun _ => v3_7_3_0) (by decide)
theorem v4_7_0_2 : Floor4 α 4 7 0 2 220 :=
  floor4_step 4 7 0 2 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_0_2) (fun _ => floor_zero _) (fun _ => v4_7_0_1) (fun _ => v3_8_0_2) (by decide)
theorem v4_7_1_1 : Floor4 α 4 7 1 1 220 :=
  floor4_step 4 7 1 1 220 0 142 142 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_1_1) (fun _ => v4_7_0_1) (fun _ => v4_7_1_0) (fun _ => v3_8_1_1) (by decide)
theorem v4_7_2_0 : Floor4 α 4 7 2 0 220 :=
  floor4_step 4 7 2 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_2_0) (fun _ => v4_7_1_0) (fun _ => floor_zero _) (fun _ => v3_8_2_0) (by decide)
theorem v4_8_0_1 : Floor4 α 4 8 0 1 220 :=
  floor4_step 4 8 0 1 220 0 142 0 142 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_0_1) (fun _ => floor_zero _) (fun _ => v4_8_0_0) (fun _ => v3_9_0_1) (by decide)
theorem v4_8_1_0 : Floor4 α 4 8 1 0 220 :=
  floor4_step 4 8 1 0 220 0 142 142 0 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_1_0) (fun _ => v4_8_0_0) (fun _ => floor_zero _) (fun _ => v3_9_1_0) (by decide)
theorem v5_0_0_7 : Floor4 α 5 0 0 7 186 :=
  floor4_step 5 0 0 7 186 0 0 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_6) (fun _ => v4_1_0_7) (by decide)
theorem v5_0_1_6 : Floor4 α 5 0 1 6 146 :=
  floor4_step 5 0 1 6 146 0 0 116 93 107 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_6) (fun _ => v5_0_1_5) (fun _ => v4_1_1_6) (by decide)
theorem v5_0_2_5 : Floor4 α 5 0 2 5 142 :=
  floor4_step 5 0 2 5 142 0 0 93 96 103 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_5) (fun _ => v5_0_2_4) (fun _ => v4_1_2_5) (by decide)
theorem v5_0_3_4 : Floor4 α 5 0 3 4 149 :=
  floor4_step 5 0 3 4 149 0 0 96 101 109 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_4) (fun _ => v5_0_3_3) (fun _ => v4_1_3_4) (by decide)
theorem v5_0_4_3 : Floor4 α 5 0 4 3 149 :=
  floor4_step 5 0 4 3 149 0 0 101 96 109 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_3) (fun _ => v5_0_4_2) (fun _ => v4_1_4_3) (by decide)
theorem v5_0_5_2 : Floor4 α 5 0 5 2 142 :=
  floor4_step 5 0 5 2 142 0 0 96 93 103 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_2) (fun _ => v5_0_5_1) (fun _ => v4_1_5_2) (by decide)
theorem v5_0_6_1 : Floor4 α 5 0 6 1 146 :=
  floor4_step 5 0 6 1 146 0 0 93 116 107 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_5_1) (fun _ => v5_0_6_0) (fun _ => v4_1_6_1) (by decide)
theorem v5_0_7_0 : Floor4 α 5 0 7 0 186 :=
  floor4_step 5 0 7 0 186 0 0 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_6_0) (fun _ => floor_zero _) (fun _ => v4_1_7_0) (by decide)
theorem v5_1_0_6 : Floor4 α 5 1 0 6 186 :=
  floor4_step 5 1 0 6 186 0 116 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_6) (fun _ => floor_zero _) (fun _ => v5_1_0_5) (fun _ => v4_2_0_6) (by decide)
theorem v5_1_1_5 : Floor4 α 5 1 1 5 162 :=
  floor4_step 5 1 1 5 162 0 93 116 105 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_5) (fun _ => v5_1_0_5) (fun _ => v5_1_1_4) (fun _ => v4_2_1_5) (by decide)
theorem v5_1_2_4 : Floor4 α 5 1 2 4 165 :=
  floor4_step 5 1 2 4 165 0 96 105 110 123 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_4) (fun _ => v5_1_1_4) (fun _ => v5_1_2_3) (fun _ => v4_2_2_4) (by decide)
theorem v5_1_3_3 : Floor4 α 5 1 3 3 169 :=
  floor4_step 5 1 3 3 169 0 101 110 110 126 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_3) (fun _ => v5_1_2_3) (fun _ => v5_1_3_2) (fun _ => v4_2_3_3) (by decide)
theorem v5_1_4_2 : Floor4 α 5 1 4 2 165 :=
  floor4_step 5 1 4 2 165 0 96 110 105 123 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_4_2) (fun _ => v5_1_3_2) (fun _ => v5_1_4_1) (fun _ => v4_2_4_2) (by decide)
theorem v5_1_5_1 : Floor4 α 5 1 5 1 162 :=
  floor4_step 5 1 5 1 162 0 93 105 116 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_5_1) (fun _ => v5_1_4_1) (fun _ => v5_1_5_0) (fun _ => v4_2_5_1) (by decide)
theorem v5_1_6_0 : Floor4 α 5 1 6 0 186 :=
  floor4_step 5 1 6 0 186 0 116 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_6_0) (fun _ => v5_1_5_0) (fun _ => floor_zero _) (fun _ => v4_2_6_0) (by decide)
theorem v5_2_0_5 : Floor4 α 5 2 0 5 186 :=
  floor4_step 5 2 0 5 186 0 116 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_5) (fun _ => floor_zero _) (fun _ => v5_2_0_4) (fun _ => v4_3_0_5) (by decide)
theorem v5_2_1_4 : Floor4 α 5 2 1 4 174 :=
  floor4_step 5 2 1 4 174 0 105 116 112 131 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_4) (fun _ => v5_2_0_4) (fun _ => v5_2_1_3) (fun _ => v4_3_1_4) (by decide)
theorem v5_2_2_3 : Floor4 α 5 2 2 3 180 :=
  floor4_step 5 2 2 3 180 0 110 112 116 136 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_3) (fun _ => v5_2_1_3) (fun _ => v5_2_2_2) (fun _ => v4_3_2_3) (by decide)
theorem v5_2_3_2 : Floor4 α 5 2 3 2 180 :=
  floor4_step 5 2 3 2 180 0 110 116 112 136 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_3_2) (fun _ => v5_2_2_2) (fun _ => v5_2_3_1) (fun _ => v4_3_3_2) (by decide)
theorem v5_2_4_1 : Floor4 α 5 2 4 1 174 :=
  floor4_step 5 2 4 1 174 0 105 112 116 131 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_4_1) (fun _ => v5_2_3_1) (fun _ => v5_2_4_0) (fun _ => v4_3_4_1) (by decide)
theorem v5_2_5_0 : Floor4 α 5 2 5 0 186 :=
  floor4_step 5 2 5 0 186 0 116 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_5_0) (fun _ => v5_2_4_0) (fun _ => floor_zero _) (fun _ => v4_3_5_0) (by decide)
theorem v5_3_0_4 : Floor4 α 5 3 0 4 186 :=
  floor4_step 5 3 0 4 186 0 116 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_4) (fun _ => floor_zero _) (fun _ => v5_3_0_3) (fun _ => v4_4_0_4) (by decide)
theorem v5_3_1_3 : Floor4 α 5 3 1 3 183 :=
  floor4_step 5 3 1 3 183 0 112 116 116 139 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_1_3) (fun _ => v5_3_0_3) (fun _ => v5_3_1_2) (fun _ => v4_4_1_3) (by decide)
theorem v5_3_2_2 : Floor4 α 5 3 2 2 186 :=
  floor4_step 5 3 2 2 186 0 116 116 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_2_2) (fun _ => v5_3_1_2) (fun _ => v5_3_2_1) (fun _ => v4_4_2_2) (by decide)
theorem v5_3_3_1 : Floor4 α 5 3 3 1 183 :=
  floor4_step 5 3 3 1 183 0 112 116 116 139 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_3_1) (fun _ => v5_3_2_1) (fun _ => v5_3_3_0) (fun _ => v4_4_3_1) (by decide)
theorem v5_3_4_0 : Floor4 α 5 3 4 0 186 :=
  floor4_step 5 3 4 0 186 0 116 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_4_0) (fun _ => v5_3_3_0) (fun _ => floor_zero _) (fun _ => v4_4_4_0) (by decide)
theorem v5_4_0_3 : Floor4 α 5 4 0 3 186 :=
  floor4_step 5 4 0 3 186 0 116 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_0_3) (fun _ => floor_zero _) (fun _ => v5_4_0_2) (fun _ => v4_5_0_3) (by decide)
theorem v5_4_1_2 : Floor4 α 5 4 1 2 186 :=
  floor4_step 5 4 1 2 186 0 116 116 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_1_2) (fun _ => v5_4_0_2) (fun _ => v5_4_1_1) (fun _ => v4_5_1_2) (by decide)
theorem v5_4_2_1 : Floor4 α 5 4 2 1 186 :=
  floor4_step 5 4 2 1 186 0 116 116 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_2_1) (fun _ => v5_4_1_1) (fun _ => v5_4_2_0) (fun _ => v4_5_2_1) (by decide)
theorem v5_4_3_0 : Floor4 α 5 4 3 0 186 :=
  floor4_step 5 4 3 0 186 0 116 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_3_0) (fun _ => v5_4_2_0) (fun _ => floor_zero _) (fun _ => v4_5_3_0) (by decide)
theorem v5_5_0_2 : Floor4 α 5 5 0 2 186 :=
  floor4_step 5 5 0 2 186 0 116 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_0_2) (fun _ => floor_zero _) (fun _ => v5_5_0_1) (fun _ => v4_6_0_2) (by decide)
theorem v5_5_1_1 : Floor4 α 5 5 1 1 186 :=
  floor4_step 5 5 1 1 186 0 116 116 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_1_1) (fun _ => v5_5_0_1) (fun _ => v5_5_1_0) (fun _ => v4_6_1_1) (by decide)
theorem v5_5_2_0 : Floor4 α 5 5 2 0 186 :=
  floor4_step 5 5 2 0 186 0 116 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_2_0) (fun _ => v5_5_1_0) (fun _ => floor_zero _) (fun _ => v4_6_2_0) (by decide)
theorem v5_6_0_1 : Floor4 α 5 6 0 1 186 :=
  floor4_step 5 6 0 1 186 0 116 0 116 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_0_1) (fun _ => floor_zero _) (fun _ => v5_6_0_0) (fun _ => v4_7_0_1) (by decide)
theorem v5_6_1_0 : Floor4 α 5 6 1 0 186 :=
  floor4_step 5 6 1 0 186 0 116 116 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_1_0) (fun _ => v5_6_0_0) (fun _ => floor_zero _) (fun _ => v4_7_1_0) (by decide)
theorem v5_7_0_0 : Floor4 α 5 7 0 0 186 :=
  floor4_step 5 7 0 0 186 0 116 0 0 142 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_6_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_8_0_0) (by decide)
theorem v6_0_0_5 : Floor4 α 6 0 0 5 155 :=
  floor4_step 6 0 0 5 155 0 0 0 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_4) (fun _ => v5_1_0_5) (by decide)
theorem v6_0_1_4 : Floor4 α 6 0 1 4 143 :=
  floor4_step 6 0 1 4 143 0 0 92 89 105 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_4) (fun _ => v6_0_1_3) (fun _ => v5_1_1_4) (by decide)
theorem v6_0_2_3 : Floor4 α 6 0 2 3 148 :=
  floor4_step 6 0 2 3 148 0 0 89 92 110 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_3) (fun _ => v6_0_2_2) (fun _ => v5_1_2_3) (by decide)
theorem v6_0_3_2 : Floor4 α 6 0 3 2 148 :=
  floor4_step 6 0 3 2 148 0 0 92 89 110 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_2) (fun _ => v6_0_3_1) (fun _ => v5_1_3_2) (by decide)
theorem v6_0_4_1 : Floor4 α 6 0 4 1 143 :=
  floor4_step 6 0 4 1 143 0 0 89 92 105 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_3_1) (fun _ => v6_0_4_0) (fun _ => v5_1_4_1) (by decide)
theorem v6_0_5_0 : Floor4 α 6 0 5 0 155 :=
  floor4_step 6 0 5 0 155 0 0 92 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_4_0) (fun _ => floor_zero _) (fun _ => v5_1_5_0) (by decide)
theorem v6_1_0_4 : Floor4 α 6 1 0 4 155 :=
  floor4_step 6 1 0 4 155 0 92 0 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_0_4) (fun _ => floor_zero _) (fun _ => v6_1_0_3) (fun _ => v5_2_0_4) (by decide)
theorem v6_1_1_3 : Floor4 α 6 1 1 3 151 :=
  floor4_step 6 1 1 3 151 0 89 92 92 112 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_1_3) (fun _ => v6_1_0_3) (fun _ => v6_1_1_2) (fun _ => v5_2_1_3) (by decide)
theorem v6_1_2_2 : Floor4 α 6 1 2 2 155 :=
  floor4_step 6 1 2 2 155 0 92 92 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_2_2) (fun _ => v6_1_1_2) (fun _ => v6_1_2_1) (fun _ => v5_2_2_2) (by decide)
theorem v6_1_3_1 : Floor4 α 6 1 3 1 151 :=
  floor4_step 6 1 3 1 151 0 89 92 92 112 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_3_1) (fun _ => v6_1_2_1) (fun _ => v6_1_3_0) (fun _ => v5_2_3_1) (by decide)
theorem v6_1_4_0 : Floor4 α 6 1 4 0 155 :=
  floor4_step 6 1 4 0 155 0 92 92 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_4_0) (fun _ => v6_1_3_0) (fun _ => floor_zero _) (fun _ => v5_2_4_0) (by decide)
theorem v6_2_0_3 : Floor4 α 6 2 0 3 155 :=
  floor4_step 6 2 0 3 155 0 92 0 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_0_3) (fun _ => floor_zero _) (fun _ => v6_2_0_2) (fun _ => v5_3_0_3) (by decide)
theorem v6_2_1_2 : Floor4 α 6 2 1 2 155 :=
  floor4_step 6 2 1 2 155 0 92 92 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_1_2) (fun _ => v6_2_0_2) (fun _ => v6_2_1_1) (fun _ => v5_3_1_2) (by decide)
theorem v6_2_2_1 : Floor4 α 6 2 2 1 155 :=
  floor4_step 6 2 2 1 155 0 92 92 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_2_1) (fun _ => v6_2_1_1) (fun _ => v6_2_2_0) (fun _ => v5_3_2_1) (by decide)
theorem v6_2_3_0 : Floor4 α 6 2 3 0 155 :=
  floor4_step 6 2 3 0 155 0 92 92 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_3_0) (fun _ => v6_2_2_0) (fun _ => floor_zero _) (fun _ => v5_3_3_0) (by decide)
theorem v6_3_0_2 : Floor4 α 6 3 0 2 155 :=
  floor4_step 6 3 0 2 155 0 92 0 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_0_2) (fun _ => floor_zero _) (fun _ => v6_3_0_1) (fun _ => v5_4_0_2) (by decide)
theorem v6_3_1_1 : Floor4 α 6 3 1 1 155 :=
  floor4_step 6 3 1 1 155 0 92 92 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_1_1) (fun _ => v6_3_0_1) (fun _ => v6_3_1_0) (fun _ => v5_4_1_1) (by decide)
theorem v6_3_2_0 : Floor4 α 6 3 2 0 155 :=
  floor4_step 6 3 2 0 155 0 92 92 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_2_0) (fun _ => v6_3_1_0) (fun _ => floor_zero _) (fun _ => v5_4_2_0) (by decide)
theorem v6_4_0_1 : Floor4 α 6 4 0 1 155 :=
  floor4_step 6 4 0 1 155 0 92 0 92 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_0_1) (fun _ => floor_zero _) (fun _ => v6_4_0_0) (fun _ => v5_5_0_1) (by decide)
theorem v6_4_1_0 : Floor4 α 6 4 1 0 155 :=
  floor4_step 6 4 1 0 155 0 92 92 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_1_0) (fun _ => v6_4_0_0) (fun _ => floor_zero _) (fun _ => v5_5_1_0) (by decide)
theorem v6_5_0_0 : Floor4 α 6 5 0 0 155 :=
  floor4_step 6 5 0 0 155 0 92 0 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_6_0_0) (by decide)
theorem v7_0_0_3 : Floor4 α 7 0 0 3 127 :=
  floor4_step 7 0 0 3 127 0 0 0 75 92 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_2) (fun _ => v6_1_0_3) (by decide)
theorem v7_0_1_2 : Floor4 α 7 0 1 2 127 :=
  floor4_step 7 0 1 2 127 0 0 75 75 92 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_2) (fun _ => v7_0_1_1) (fun _ => v6_1_1_2) (by decide)
theorem v7_0_2_1 : Floor4 α 7 0 2 1 127 :=
  floor4_step 7 0 2 1 127 0 0 75 75 92 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_1_1) (fun _ => v7_0_2_0) (fun _ => v6_1_2_1) (by decide)
theorem v7_0_3_0 : Floor4 α 7 0 3 0 127 :=
  floor4_step 7 0 3 0 127 0 0 75 0 92 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_2_0) (fun _ => floor_zero _) (fun _ => v6_1_3_0) (by decide)
theorem v7_1_0_2 : Floor4 α 7 1 0 2 127 :=
  floor4_step 7 1 0 2 127 0 75 0 75 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_0_2) (fun _ => floor_zero _) (fun _ => v7_1_0_1) (fun _ => v6_2_0_2) (by decide)
theorem v7_1_1_1 : Floor4 α 7 1 1 1 127 :=
  floor4_step 7 1 1 1 127 0 75 75 75 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_1_1) (fun _ => v7_1_0_1) (fun _ => v7_1_1_0) (fun _ => v6_2_1_1) (by decide)
theorem v7_1_2_0 : Floor4 α 7 1 2 0 127 :=
  floor4_step 7 1 2 0 127 0 75 75 0 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_2_0) (fun _ => v7_1_1_0) (fun _ => floor_zero _) (fun _ => v6_2_2_0) (by decide)
theorem v7_2_0_1 : Floor4 α 7 2 0 1 127 :=
  floor4_step 7 2 0 1 127 0 75 0 75 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_0_1) (fun _ => floor_zero _) (fun _ => v7_2_0_0) (fun _ => v6_3_0_1) (by decide)
theorem v7_2_1_0 : Floor4 α 7 2 1 0 127 :=
  floor4_step 7 2 1 0 127 0 75 75 0 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_1_0) (fun _ => v7_2_0_0) (fun _ => floor_zero _) (fun _ => v6_3_1_0) (by decide)
theorem v7_3_0_0 : Floor4 α 7 3 0 0 127 :=
  floor4_step 7 3 0 0 127 0 75 0 0 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_4_0_0) (by decide)
theorem v8_0_0_1 : Floor4 α 8 0 0 1 118 :=
  floor4_step 8 0 0 1 118 48 0 0 86 0 (by decide)
    (fun _ => v7_0_0_1) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_0) (fun _ => floor_zero _) (by decide)
theorem v8_0_1_0 : Floor4 α 8 0 1 0 118 :=
  floor4_step 8 0 1 0 118 48 0 86 0 0 (by decide)
    (fun _ => v7_0_1_0) (fun _ => floor_zero _) (fun _ => v8_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v8_1_0_0 : Floor4 α 8 1 0 0 118 :=
  floor4_step 8 1 0 0 118 48 86 0 0 0 (by decide)
    (fun _ => v7_1_0_0) (fun _ => v8_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
