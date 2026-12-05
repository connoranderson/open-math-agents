import SevenMixedTable25M15
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_16 : Floor4 α 0 0 0 16 254 :=
  floor4_step 0 0 0 16 254 0 0 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_15) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_15 : Floor4 α 0 0 1 15 174 :=
  floor4_step 0 0 1 15 174 0 0 174 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_15) (fun _ => v0_0_1_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_14 : Floor4 α 0 0 2 14 140 :=
  floor4_step 0 0 2 14 140 0 0 116 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_14) (fun _ => v0_0_2_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_13 : Floor4 α 0 0 3 13 124 :=
  floor4_step 0 0 3 13 124 0 0 93 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_13) (fun _ => v0_0_3_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_12 : Floor4 α 0 0 4 12 116 :=
  floor4_step 0 0 4 12 116 0 0 83 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_12) (fun _ => v0_0_4_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_11 : Floor4 α 0 0 5 11 111 :=
  floor4_step 0 0 5 11 111 0 0 78 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_11) (fun _ => v0_0_5_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_10 : Floor4 α 0 0 6 10 109 :=
  floor4_step 0 0 6 10 109 0 0 75 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_10) (fun _ => v0_0_6_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_9 : Floor4 α 0 0 7 9 108 :=
  floor4_step 0 0 7 9 108 0 0 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_9) (fun _ => v0_0_7_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_8 : Floor4 α 0 0 8 8 108 :=
  floor4_step 0 0 8 8 108 0 0 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_8) (fun _ => v0_0_8_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_7 : Floor4 α 0 0 9 7 108 :=
  floor4_step 0 0 9 7 108 0 0 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_7) (fun _ => v0_0_9_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_6 : Floor4 α 0 0 10 6 109 :=
  floor4_step 0 0 10 6 109 0 0 74 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_6) (fun _ => v0_0_10_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_5 : Floor4 α 0 0 11 5 111 :=
  floor4_step 0 0 11 5 111 0 0 75 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_5) (fun _ => v0_0_11_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_4 : Floor4 α 0 0 12 4 116 :=
  floor4_step 0 0 12 4 116 0 0 78 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_4) (fun _ => v0_0_12_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_3 : Floor4 α 0 0 13 3 124 :=
  floor4_step 0 0 13 3 124 0 0 83 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_3) (fun _ => v0_0_13_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_2 : Floor4 α 0 0 14 2 140 :=
  floor4_step 0 0 14 2 140 0 0 93 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_2) (fun _ => v0_0_14_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_1 : Floor4 α 0 0 15 1 174 :=
  floor4_step 0 0 15 1 174 0 0 116 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_1) (fun _ => v0_0_15_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_16_0 : Floor4 α 0 0 16 0 254 :=
  floor4_step 0 0 16 0 254 0 0 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_15_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_15 : Floor4 α 0 1 0 15 254 :=
  floor4_step 0 1 0 15 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_15) (fun _ => floor_zero _) (fun _ => v0_1_0_14) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_14 : Floor4 α 0 1 1 14 174 :=
  floor4_step 0 1 1 14 174 0 116 174 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_14) (fun _ => v0_1_0_14) (fun _ => v0_1_1_13) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_13 : Floor4 α 0 1 2 13 140 :=
  floor4_step 0 1 2 13 140 0 93 116 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_13) (fun _ => v0_1_1_13) (fun _ => v0_1_2_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_12 : Floor4 α 0 1 3 12 124 :=
  floor4_step 0 1 3 12 124 0 83 93 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_12) (fun _ => v0_1_2_12) (fun _ => v0_1_3_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_11 : Floor4 α 0 1 4 11 116 :=
  floor4_step 0 1 4 11 116 0 78 83 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_11) (fun _ => v0_1_3_11) (fun _ => v0_1_4_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_10 : Floor4 α 0 1 5 10 111 :=
  floor4_step 0 1 5 10 111 0 75 78 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_10) (fun _ => v0_1_4_10) (fun _ => v0_1_5_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_9 : Floor4 α 0 1 6 9 109 :=
  floor4_step 0 1 6 9 109 0 74 75 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_9) (fun _ => v0_1_5_9) (fun _ => v0_1_6_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_8 : Floor4 α 0 1 7 8 108 :=
  floor4_step 0 1 7 8 108 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_8) (fun _ => v0_1_6_8) (fun _ => v0_1_7_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_7 : Floor4 α 0 1 8 7 108 :=
  floor4_step 0 1 8 7 108 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_7) (fun _ => v0_1_7_7) (fun _ => v0_1_8_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_6 : Floor4 α 0 1 9 6 109 :=
  floor4_step 0 1 9 6 109 0 74 74 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_6) (fun _ => v0_1_8_6) (fun _ => v0_1_9_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_5 : Floor4 α 0 1 10 5 111 :=
  floor4_step 0 1 10 5 111 0 75 75 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_5) (fun _ => v0_1_9_5) (fun _ => v0_1_10_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_4 : Floor4 α 0 1 11 4 116 :=
  floor4_step 0 1 11 4 116 0 78 78 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_4) (fun _ => v0_1_10_4) (fun _ => v0_1_11_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_3 : Floor4 α 0 1 12 3 124 :=
  floor4_step 0 1 12 3 124 0 83 83 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_3) (fun _ => v0_1_11_3) (fun _ => v0_1_12_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_2 : Floor4 α 0 1 13 2 140 :=
  floor4_step 0 1 13 2 140 0 93 93 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_2) (fun _ => v0_1_12_2) (fun _ => v0_1_13_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_14_1 : Floor4 α 0 1 14 1 174 :=
  floor4_step 0 1 14 1 174 0 116 116 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_14_1) (fun _ => v0_1_13_1) (fun _ => v0_1_14_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_15_0 : Floor4 α 0 1 15 0 254 :=
  floor4_step 0 1 15 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_15_0) (fun _ => v0_1_14_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_14 : Floor4 α 0 2 0 14 254 :=
  floor4_step 0 2 0 14 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_14) (fun _ => floor_zero _) (fun _ => v0_2_0_13) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_13 : Floor4 α 0 2 1 13 174 :=
  floor4_step 0 2 1 13 174 0 116 174 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_13) (fun _ => v0_2_0_13) (fun _ => v0_2_1_12) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_12 : Floor4 α 0 2 2 12 140 :=
  floor4_step 0 2 2 12 140 0 93 116 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_12) (fun _ => v0_2_1_12) (fun _ => v0_2_2_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_11 : Floor4 α 0 2 3 11 124 :=
  floor4_step 0 2 3 11 124 0 83 93 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_11) (fun _ => v0_2_2_11) (fun _ => v0_2_3_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_10 : Floor4 α 0 2 4 10 116 :=
  floor4_step 0 2 4 10 116 0 78 83 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_10) (fun _ => v0_2_3_10) (fun _ => v0_2_4_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_9 : Floor4 α 0 2 5 9 111 :=
  floor4_step 0 2 5 9 111 0 75 78 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_9) (fun _ => v0_2_4_9) (fun _ => v0_2_5_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_8 : Floor4 α 0 2 6 8 109 :=
  floor4_step 0 2 6 8 109 0 74 75 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_8) (fun _ => v0_2_5_8) (fun _ => v0_2_6_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_7 : Floor4 α 0 2 7 7 108 :=
  floor4_step 0 2 7 7 108 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_7) (fun _ => v0_2_6_7) (fun _ => v0_2_7_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_6 : Floor4 α 0 2 8 6 109 :=
  floor4_step 0 2 8 6 109 0 74 74 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_6) (fun _ => v0_2_7_6) (fun _ => v0_2_8_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_5 : Floor4 α 0 2 9 5 111 :=
  floor4_step 0 2 9 5 111 0 75 75 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_5) (fun _ => v0_2_8_5) (fun _ => v0_2_9_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_4 : Floor4 α 0 2 10 4 116 :=
  floor4_step 0 2 10 4 116 0 78 78 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_4) (fun _ => v0_2_9_4) (fun _ => v0_2_10_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_3 : Floor4 α 0 2 11 3 124 :=
  floor4_step 0 2 11 3 124 0 83 83 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_3) (fun _ => v0_2_10_3) (fun _ => v0_2_11_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_2 : Floor4 α 0 2 12 2 140 :=
  floor4_step 0 2 12 2 140 0 93 93 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_2) (fun _ => v0_2_11_2) (fun _ => v0_2_12_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_13_1 : Floor4 α 0 2 13 1 174 :=
  floor4_step 0 2 13 1 174 0 116 116 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_13_1) (fun _ => v0_2_12_1) (fun _ => v0_2_13_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_14_0 : Floor4 α 0 2 14 0 254 :=
  floor4_step 0 2 14 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_14_0) (fun _ => v0_2_13_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_13 : Floor4 α 0 3 0 13 254 :=
  floor4_step 0 3 0 13 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_13) (fun _ => floor_zero _) (fun _ => v0_3_0_12) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_12 : Floor4 α 0 3 1 12 174 :=
  floor4_step 0 3 1 12 174 0 116 174 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_12) (fun _ => v0_3_0_12) (fun _ => v0_3_1_11) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_11 : Floor4 α 0 3 2 11 140 :=
  floor4_step 0 3 2 11 140 0 93 116 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_11) (fun _ => v0_3_1_11) (fun _ => v0_3_2_10) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_10 : Floor4 α 0 3 3 10 124 :=
  floor4_step 0 3 3 10 124 0 83 93 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_10) (fun _ => v0_3_2_10) (fun _ => v0_3_3_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_9 : Floor4 α 0 3 4 9 116 :=
  floor4_step 0 3 4 9 116 0 78 83 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_9) (fun _ => v0_3_3_9) (fun _ => v0_3_4_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_8 : Floor4 α 0 3 5 8 111 :=
  floor4_step 0 3 5 8 111 0 75 78 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_8) (fun _ => v0_3_4_8) (fun _ => v0_3_5_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_7 : Floor4 α 0 3 6 7 109 :=
  floor4_step 0 3 6 7 109 0 74 75 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_7) (fun _ => v0_3_5_7) (fun _ => v0_3_6_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_6 : Floor4 α 0 3 7 6 109 :=
  floor4_step 0 3 7 6 109 0 74 74 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_6) (fun _ => v0_3_6_6) (fun _ => v0_3_7_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_5 : Floor4 α 0 3 8 5 111 :=
  floor4_step 0 3 8 5 111 0 75 75 78 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_5) (fun _ => v0_3_7_5) (fun _ => v0_3_8_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_4 : Floor4 α 0 3 9 4 116 :=
  floor4_step 0 3 9 4 116 0 78 78 83 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_4) (fun _ => v0_3_8_4) (fun _ => v0_3_9_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_3 : Floor4 α 0 3 10 3 124 :=
  floor4_step 0 3 10 3 124 0 83 83 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_3) (fun _ => v0_3_9_3) (fun _ => v0_3_10_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_11_2 : Floor4 α 0 3 11 2 140 :=
  floor4_step 0 3 11 2 140 0 93 93 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_11_2) (fun _ => v0_3_10_2) (fun _ => v0_3_11_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_12_1 : Floor4 α 0 3 12 1 174 :=
  floor4_step 0 3 12 1 174 0 116 116 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_12_1) (fun _ => v0_3_11_1) (fun _ => v0_3_12_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_13_0 : Floor4 α 0 3 13 0 254 :=
  floor4_step 0 3 13 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_13_0) (fun _ => v0_3_12_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_12 : Floor4 α 0 4 0 12 254 :=
  floor4_step 0 4 0 12 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_12) (fun _ => floor_zero _) (fun _ => v0_4_0_11) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_11 : Floor4 α 0 4 1 11 175 :=
  floor4_step 0 4 1 11 175 0 116 174 117 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_11) (fun _ => v0_4_0_11) (fun _ => v0_4_1_10) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_10 : Floor4 α 0 4 2 10 142 :=
  floor4_step 0 4 2 10 142 0 93 117 95 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_10) (fun _ => v0_4_1_10) (fun _ => v0_4_2_9) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_9 : Floor4 α 0 4 3 9 127 :=
  floor4_step 0 4 3 9 127 0 83 95 86 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_9) (fun _ => v0_4_2_9) (fun _ => v0_4_3_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_8 : Floor4 α 0 4 4 8 120 :=
  floor4_step 0 4 4 8 120 0 78 86 82 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_8) (fun _ => v0_4_3_8) (fun _ => v0_4_4_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_7 : Floor4 α 0 4 5 7 116 :=
  floor4_step 0 4 5 7 116 0 75 82 80 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_7) (fun _ => v0_4_4_7) (fun _ => v0_4_5_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_6 : Floor4 α 0 4 6 6 115 :=
  floor4_step 0 4 6 6 115 0 74 80 80 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_6) (fun _ => v0_4_5_6) (fun _ => v0_4_6_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_5 : Floor4 α 0 4 7 5 116 :=
  floor4_step 0 4 7 5 116 0 75 80 82 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_5) (fun _ => v0_4_6_5) (fun _ => v0_4_7_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_4 : Floor4 α 0 4 8 4 120 :=
  floor4_step 0 4 8 4 120 0 78 82 86 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_4) (fun _ => v0_4_7_4) (fun _ => v0_4_8_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_3 : Floor4 α 0 4 9 3 127 :=
  floor4_step 0 4 9 3 127 0 83 86 95 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_3) (fun _ => v0_4_8_3) (fun _ => v0_4_9_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_10_2 : Floor4 α 0 4 10 2 142 :=
  floor4_step 0 4 10 2 142 0 93 95 117 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_10_2) (fun _ => v0_4_9_2) (fun _ => v0_4_10_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_11_1 : Floor4 α 0 4 11 1 175 :=
  floor4_step 0 4 11 1 175 0 116 117 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_11_1) (fun _ => v0_4_10_1) (fun _ => v0_4_11_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_12_0 : Floor4 α 0 4 12 0 254 :=
  floor4_step 0 4 12 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_12_0) (fun _ => v0_4_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_11 : Floor4 α 0 5 0 11 254 :=
  floor4_step 0 5 0 11 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_11) (fun _ => floor_zero _) (fun _ => v0_5_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_10 : Floor4 α 0 5 1 10 179 :=
  floor4_step 0 5 1 10 179 0 117 174 121 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_10) (fun _ => v0_5_0_10) (fun _ => v0_5_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_9 : Floor4 α 0 5 2 9 149 :=
  floor4_step 0 5 2 9 149 0 95 121 102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_9) (fun _ => v0_5_1_9) (fun _ => v0_5_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_8 : Floor4 α 0 5 3 8 136 :=
  floor4_step 0 5 3 8 136 0 86 102 95 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_8) (fun _ => v0_5_2_8) (fun _ => v0_5_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_7 : Floor4 α 0 5 4 7 131 :=
  floor4_step 0 5 4 7 131 0 82 95 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_7) (fun _ => v0_5_3_7) (fun _ => v0_5_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_6 : Floor4 α 0 5 5 6 129 :=
  floor4_step 0 5 5 6 129 0 80 93 92 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_6) (fun _ => v0_5_4_6) (fun _ => v0_5_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_5 : Floor4 α 0 5 6 5 129 :=
  floor4_step 0 5 6 5 129 0 80 92 93 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_5) (fun _ => v0_5_5_5) (fun _ => v0_5_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_4 : Floor4 α 0 5 7 4 131 :=
  floor4_step 0 5 7 4 131 0 82 93 95 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_4) (fun _ => v0_5_6_4) (fun _ => v0_5_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_3 : Floor4 α 0 5 8 3 136 :=
  floor4_step 0 5 8 3 136 0 86 95 102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_3) (fun _ => v0_5_7_3) (fun _ => v0_5_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_2 : Floor4 α 0 5 9 2 149 :=
  floor4_step 0 5 9 2 149 0 95 102 121 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_2) (fun _ => v0_5_8_2) (fun _ => v0_5_9_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_10_1 : Floor4 α 0 5 10 1 179 :=
  floor4_step 0 5 10 1 179 0 117 121 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_10_1) (fun _ => v0_5_9_1) (fun _ => v0_5_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_11_0 : Floor4 α 0 5 11 0 254 :=
  floor4_step 0 5 11 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_11_0) (fun _ => v0_5_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_10 : Floor4 α 0 6 0 10 254 :=
  floor4_step 0 6 0 10 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_10) (fun _ => floor_zero _) (fun _ => v0_6_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_9 : Floor4 α 0 6 1 9 187 :=
  floor4_step 0 6 1 9 187 0 121 174 128 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_9) (fun _ => v0_6_0_9) (fun _ => v0_6_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_8 : Floor4 α 0 6 2 8 162 :=
  floor4_step 0 6 2 8 162 0 102 128 114 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_8) (fun _ => v0_6_1_8) (fun _ => v0_6_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_7 : Floor4 α 0 6 3 7 154 :=
  floor4_step 0 6 3 7 154 0 95 114 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_7) (fun _ => v0_6_2_7) (fun _ => v0_6_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_6 : Floor4 α 0 6 4 6 152 :=
  floor4_step 0 6 4 6 152 0 93 111 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_6) (fun _ => v0_6_3_6) (fun _ => v0_6_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_5 : Floor4 α 0 6 5 5 152 :=
  floor4_step 0 6 5 5 152 0 92 111 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_5) (fun _ => v0_6_4_5) (fun _ => v0_6_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_4 : Floor4 α 0 6 6 4 152 :=
  floor4_step 0 6 6 4 152 0 93 111 111 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_4) (fun _ => v0_6_5_4) (fun _ => v0_6_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_3 : Floor4 α 0 6 7 3 154 :=
  floor4_step 0 6 7 3 154 0 95 111 114 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_3) (fun _ => v0_6_6_3) (fun _ => v0_6_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_8_2 : Floor4 α 0 6 8 2 162 :=
  floor4_step 0 6 8 2 162 0 102 114 128 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_8_2) (fun _ => v0_6_7_2) (fun _ => v0_6_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_9_1 : Floor4 α 0 6 9 1 187 :=
  floor4_step 0 6 9 1 187 0 121 128 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_9_1) (fun _ => v0_6_8_1) (fun _ => v0_6_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_10_0 : Floor4 α 0 6 10 0 254 :=
  floor4_step 0 6 10 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_10_0) (fun _ => v0_6_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_9 : Floor4 α 0 7 0 9 254 :=
  floor4_step 0 7 0 9 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_9) (fun _ => floor_zero _) (fun _ => v0_7_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_8 : Floor4 α 0 7 1 8 198 :=
  floor4_step 0 7 1 8 198 0 128 174 138 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_8) (fun _ => v0_7_0_8) (fun _ => v0_7_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_7 : Floor4 α 0 7 2 7 181 :=
  floor4_step 0 7 2 7 181 0 114 138 130 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_7) (fun _ => v0_7_1_7) (fun _ => v0_7_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_6 : Floor4 α 0 7 3 6 178 :=
  floor4_step 0 7 3 6 178 0 111 130 131 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_6) (fun _ => v0_7_2_6) (fun _ => v0_7_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_5 : Floor4 α 0 7 4 5 179 :=
  floor4_step 0 7 4 5 179 0 111 131 132 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_5) (fun _ => v0_7_3_5) (fun _ => v0_7_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_4 : Floor4 α 0 7 5 4 179 :=
  floor4_step 0 7 5 4 179 0 111 132 131 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_4) (fun _ => v0_7_4_4) (fun _ => v0_7_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_6_3 : Floor4 α 0 7 6 3 178 :=
  floor4_step 0 7 6 3 178 0 111 131 130 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_6_3) (fun _ => v0_7_5_3) (fun _ => v0_7_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_7_2 : Floor4 α 0 7 7 2 181 :=
  floor4_step 0 7 7 2 181 0 114 130 138 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_7_2) (fun _ => v0_7_6_2) (fun _ => v0_7_7_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_8_1 : Floor4 α 0 7 8 1 198 :=
  floor4_step 0 7 8 1 198 0 128 138 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_8_1) (fun _ => v0_7_7_1) (fun _ => v0_7_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_9_0 : Floor4 α 0 7 9 0 254 :=
  floor4_step 0 7 9 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_9_0) (fun _ => v0_7_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_8 : Floor4 α 0 8 0 8 254 :=
  floor4_step 0 8 0 8 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_8) (fun _ => floor_zero _) (fun _ => v0_8_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_7 : Floor4 α 0 8 1 7 211 :=
  floor4_step 0 8 1 7 211 0 138 174 148 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_7) (fun _ => v0_8_0_7) (fun _ => v0_8_1_6) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_6 : Floor4 α 0 8 2 6 202 :=
  floor4_step 0 8 2 6 202 0 130 148 146 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_6) (fun _ => v0_8_1_6) (fun _ => v0_8_2_5) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_5 : Floor4 α 0 8 3 5 204 :=
  floor4_step 0 8 3 5 204 0 131 146 150 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_5) (fun _ => v0_8_2_5) (fun _ => v0_8_3_4) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_4 : Floor4 α 0 8 4 4 206 :=
  floor4_step 0 8 4 4 206 0 132 150 150 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_4) (fun _ => v0_8_3_4) (fun _ => v0_8_4_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_5_3 : Floor4 α 0 8 5 3 204 :=
  floor4_step 0 8 5 3 204 0 131 150 146 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_5_3) (fun _ => v0_8_4_3) (fun _ => v0_8_5_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_6_2 : Floor4 α 0 8 6 2 202 :=
  floor4_step 0 8 6 2 202 0 130 146 148 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_6_2) (fun _ => v0_8_5_2) (fun _ => v0_8_6_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_7_1 : Floor4 α 0 8 7 1 211 :=
  floor4_step 0 8 7 1 211 0 138 148 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_7_1) (fun _ => v0_8_6_1) (fun _ => v0_8_7_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_8_0 : Floor4 α 0 8 8 0 254 :=
  floor4_step 0 8 8 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_8_0) (fun _ => v0_8_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_7 : Floor4 α 0 9 0 7 254 :=
  floor4_step 0 9 0 7 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_7) (fun _ => floor_zero _) (fun _ => v0_9_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_6 : Floor4 α 0 9 1 6 224 :=
  floor4_step 0 9 1 6 224 0 148 174 158 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_6) (fun _ => v0_9_0_6) (fun _ => v0_9_1_5) (fun _ => floor_zero _) (by decide)
theorem v0_9_2_5 : Floor4 α 0 9 2 5 222 :=
  floor4_step 0 9 2 5 222 0 146 158 161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_2_5) (fun _ => v0_9_1_5) (fun _ => v0_9_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_9_3_4 : Floor4 α 0 9 3 4 226 :=
  floor4_step 0 9 3 4 226 0 150 161 163 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_3_4) (fun _ => v0_9_2_4) (fun _ => v0_9_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_9_4_3 : Floor4 α 0 9 4 3 226 :=
  floor4_step 0 9 4 3 226 0 150 163 161 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_4_3) (fun _ => v0_9_3_3) (fun _ => v0_9_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_9_5_2 : Floor4 α 0 9 5 2 222 :=
  floor4_step 0 9 5 2 222 0 146 161 158 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_5_2) (fun _ => v0_9_4_2) (fun _ => v0_9_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_9_6_1 : Floor4 α 0 9 6 1 224 :=
  floor4_step 0 9 6 1 224 0 148 158 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_6_1) (fun _ => v0_9_5_1) (fun _ => v0_9_6_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_7_0 : Floor4 α 0 9 7 0 254 :=
  floor4_step 0 9 7 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_7_0) (fun _ => v0_9_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_14 : Floor4 α 1 0 0 14 224 :=
  floor4_step 1 0 0 14 224 0 0 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_13) (fun _ => v0_1_0_14) (by decide)
theorem v1_0_1_13 : Floor4 α 1 0 1 13 151 :=
  floor4_step 1 0 1 13 151 0 0 151 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_13) (fun _ => v1_0_1_12) (fun _ => v0_1_1_13) (by decide)
theorem v1_0_2_12 : Floor4 α 1 0 2 12 119 :=
  floor4_step 1 0 2 12 119 0 0 98 77 93 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_12) (fun _ => v1_0_2_11) (fun _ => v0_1_2_12) (by decide)
theorem v1_0_3_11 : Floor4 α 1 0 3 11 105 :=
  floor4_step 1 0 3 11 105 0 0 77 68 83 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_11) (fun _ => v1_0_3_10) (fun _ => v0_1_3_11) (by decide)
theorem v1_0_4_10 : Floor4 α 1 0 4 10 97 :=
  floor4_step 1 0 4 10 97 0 0 68 63 78 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_10) (fun _ => v1_0_4_9) (fun _ => v0_1_4_10) (by decide)
theorem v1_0_5_9 : Floor4 α 1 0 5 9 93 :=
  floor4_step 1 0 5 9 93 0 0 63 61 75 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_9) (fun _ => v1_0_5_8) (fun _ => v0_1_5_9) (by decide)
theorem v1_0_6_8 : Floor4 α 1 0 6 8 92 :=
  floor4_step 1 0 6 8 92 0 0 61 61 74 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_8) (fun _ => v1_0_6_7) (fun _ => v0_1_6_8) (by decide)
theorem v1_0_7_7 : Floor4 α 1 0 7 7 92 :=
  floor4_step 1 0 7 7 92 0 0 61 61 74 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_7) (fun _ => v1_0_7_6) (fun _ => v0_1_7_7) (by decide)
theorem v1_0_8_6 : Floor4 α 1 0 8 6 92 :=
  floor4_step 1 0 8 6 92 0 0 61 61 74 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_6) (fun _ => v1_0_8_5) (fun _ => v0_1_8_6) (by decide)
theorem v1_0_9_5 : Floor4 α 1 0 9 5 93 :=
  floor4_step 1 0 9 5 93 0 0 61 63 75 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_5) (fun _ => v1_0_9_4) (fun _ => v0_1_9_5) (by decide)
theorem v1_0_10_4 : Floor4 α 1 0 10 4 97 :=
  floor4_step 1 0 10 4 97 0 0 63 68 78 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_4) (fun _ => v1_0_10_3) (fun _ => v0_1_10_4) (by decide)
theorem v1_0_11_3 : Floor4 α 1 0 11 3 105 :=
  floor4_step 1 0 11 3 105 0 0 68 77 83 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_10_3) (fun _ => v1_0_11_2) (fun _ => v0_1_11_3) (by decide)
theorem v1_0_12_2 : Floor4 α 1 0 12 2 119 :=
  floor4_step 1 0 12 2 119 0 0 77 98 93 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_11_2) (fun _ => v1_0_12_1) (fun _ => v0_1_12_2) (by decide)
theorem v1_0_13_1 : Floor4 α 1 0 13 1 151 :=
  floor4_step 1 0 13 1 151 0 0 98 151 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_1) (fun _ => v1_0_13_0) (fun _ => v0_1_13_1) (by decide)
theorem v1_0_14_0 : Floor4 α 1 0 14 0 224 :=
  floor4_step 1 0 14 0 224 0 0 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_13_0) (fun _ => floor_zero _) (fun _ => v0_1_14_0) (by decide)
theorem v1_1_0_13 : Floor4 α 1 1 0 13 224 :=
  floor4_step 1 1 0 13 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_0_13) (fun _ => floor_zero _) (fun _ => v1_1_0_12) (fun _ => v0_2_0_13) (by decide)
theorem v1_1_1_12 : Floor4 α 1 1 1 12 151 :=
  floor4_step 1 1 1 12 151 0 98 151 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_1_12) (fun _ => v1_1_0_12) (fun _ => v1_1_1_11) (fun _ => v0_2_1_12) (by decide)
theorem v1_1_2_11 : Floor4 α 1 1 2 11 119 :=
  floor4_step 1 1 2 11 119 0 77 98 77 93 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_11) (fun _ => v1_1_1_11) (fun _ => v1_1_2_10) (fun _ => v0_2_2_11) (by decide)
theorem v1_1_3_10 : Floor4 α 1 1 3 10 105 :=
  floor4_step 1 1 3 10 105 0 68 77 68 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_10) (fun _ => v1_1_2_10) (fun _ => v1_1_3_9) (fun _ => v0_2_3_10) (by decide)
theorem v1_1_4_9 : Floor4 α 1 1 4 9 97 :=
  floor4_step 1 1 4 9 97 0 63 68 63 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_9) (fun _ => v1_1_3_9) (fun _ => v1_1_4_8) (fun _ => v0_2_4_9) (by decide)
theorem v1_1_5_8 : Floor4 α 1 1 5 8 93 :=
  floor4_step 1 1 5 8 93 0 61 63 61 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_8) (fun _ => v1_1_4_8) (fun _ => v1_1_5_7) (fun _ => v0_2_5_8) (by decide)
theorem v1_1_6_7 : Floor4 α 1 1 6 7 92 :=
  floor4_step 1 1 6 7 92 0 61 61 61 74 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_7) (fun _ => v1_1_5_7) (fun _ => v1_1_6_6) (fun _ => v0_2_6_7) (by decide)
theorem v1_1_7_6 : Floor4 α 1 1 7 6 92 :=
  floor4_step 1 1 7 6 92 0 61 61 61 74 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_6) (fun _ => v1_1_6_6) (fun _ => v1_1_7_5) (fun _ => v0_2_7_6) (by decide)
theorem v1_1_8_5 : Floor4 α 1 1 8 5 93 :=
  floor4_step 1 1 8 5 93 0 61 61 63 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_8_5) (fun _ => v1_1_7_5) (fun _ => v1_1_8_4) (fun _ => v0_2_8_5) (by decide)
theorem v1_1_9_4 : Floor4 α 1 1 9 4 97 :=
  floor4_step 1 1 9 4 97 0 63 63 68 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_4) (fun _ => v1_1_8_4) (fun _ => v1_1_9_3) (fun _ => v0_2_9_4) (by decide)
theorem v1_1_10_3 : Floor4 α 1 1 10 3 105 :=
  floor4_step 1 1 10 3 105 0 68 68 77 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_10_3) (fun _ => v1_1_9_3) (fun _ => v1_1_10_2) (fun _ => v0_2_10_3) (by decide)
theorem v1_1_11_2 : Floor4 α 1 1 11 2 119 :=
  floor4_step 1 1 11 2 119 0 77 77 98 93 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_11_2) (fun _ => v1_1_10_2) (fun _ => v1_1_11_1) (fun _ => v0_2_11_2) (by decide)
theorem v1_1_12_1 : Floor4 α 1 1 12 1 151 :=
  floor4_step 1 1 12 1 151 0 98 98 151 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_12_1) (fun _ => v1_1_11_1) (fun _ => v1_1_12_0) (fun _ => v0_2_12_1) (by decide)
theorem v1_1_13_0 : Floor4 α 1 1 13 0 224 :=
  floor4_step 1 1 13 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_13_0) (fun _ => v1_1_12_0) (fun _ => floor_zero _) (fun _ => v0_2_13_0) (by decide)
theorem v1_2_0_12 : Floor4 α 1 2 0 12 224 :=
  floor4_step 1 2 0 12 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_0_12) (fun _ => floor_zero _) (fun _ => v1_2_0_11) (fun _ => v0_3_0_12) (by decide)
theorem v1_2_1_11 : Floor4 α 1 2 1 11 151 :=
  floor4_step 1 2 1 11 151 0 98 151 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_1_11) (fun _ => v1_2_0_11) (fun _ => v1_2_1_10) (fun _ => v0_3_1_11) (by decide)
theorem v1_2_2_10 : Floor4 α 1 2 2 10 120 :=
  floor4_step 1 2 2 10 120 0 77 98 78 93 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_10) (fun _ => v1_2_1_10) (fun _ => v1_2_2_9) (fun _ => v0_3_2_10) (by decide)
theorem v1_2_3_9 : Floor4 α 1 2 3 9 106 :=
  floor4_step 1 2 3 9 106 0 68 78 69 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_9) (fun _ => v1_2_2_9) (fun _ => v1_2_3_8) (fun _ => v0_3_3_9) (by decide)
theorem v1_2_4_8 : Floor4 α 1 2 4 8 98 :=
  floor4_step 1 2 4 8 98 51 63 69 65 0 (by decide)
    (fun _ => v0_2_4_8) (fun _ => v1_1_4_8) (fun _ => v1_2_3_8) (fun _ => v1_2_4_7) (fun _ => floor_zero _) (by decide)
theorem v1_2_5_7 : Floor4 α 1 2 5 7 95 :=
  floor4_step 1 2 5 7 95 49 61 65 64 0 (by decide)
    (fun _ => v0_2_5_7) (fun _ => v1_1_5_7) (fun _ => v1_2_4_7) (fun _ => v1_2_5_6) (fun _ => floor_zero _) (by decide)
theorem v1_2_6_6 : Floor4 α 1 2 6 6 95 :=
  floor4_step 1 2 6 6 95 0 61 64 64 74 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_6) (fun _ => v1_2_5_6) (fun _ => v1_2_6_5) (fun _ => v0_3_6_6) (by decide)
theorem v1_2_7_5 : Floor4 α 1 2 7 5 95 :=
  floor4_step 1 2 7 5 95 49 61 64 65 0 (by decide)
    (fun _ => v0_2_7_5) (fun _ => v1_1_7_5) (fun _ => v1_2_6_5) (fun _ => v1_2_7_4) (fun _ => floor_zero _) (by decide)
theorem v1_2_8_4 : Floor4 α 1 2 8 4 98 :=
  floor4_step 1 2 8 4 98 51 63 65 69 0 (by decide)
    (fun _ => v0_2_8_4) (fun _ => v1_1_8_4) (fun _ => v1_2_7_4) (fun _ => v1_2_8_3) (fun _ => floor_zero _) (by decide)
theorem v1_2_9_3 : Floor4 α 1 2 9 3 106 :=
  floor4_step 1 2 9 3 106 0 68 69 78 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_9_3) (fun _ => v1_2_8_3) (fun _ => v1_2_9_2) (fun _ => v0_3_9_3) (by decide)
theorem v1_2_10_2 : Floor4 α 1 2 10 2 120 :=
  floor4_step 1 2 10 2 120 0 77 78 98 93 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_10_2) (fun _ => v1_2_9_2) (fun _ => v1_2_10_1) (fun _ => v0_3_10_2) (by decide)
theorem v1_2_11_1 : Floor4 α 1 2 11 1 151 :=
  floor4_step 1 2 11 1 151 0 98 98 151 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_11_1) (fun _ => v1_2_10_1) (fun _ => v1_2_11_0) (fun _ => v0_3_11_1) (by decide)
theorem v1_2_12_0 : Floor4 α 1 2 12 0 224 :=
  floor4_step 1 2 12 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_12_0) (fun _ => v1_2_11_0) (fun _ => floor_zero _) (fun _ => v0_3_12_0) (by decide)
theorem v1_3_0_11 : Floor4 α 1 3 0 11 224 :=
  floor4_step 1 3 0 11 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_0_11) (fun _ => floor_zero _) (fun _ => v1_3_0_10) (fun _ => v0_4_0_11) (by decide)
theorem v1_3_1_10 : Floor4 α 1 3 1 10 153 :=
  floor4_step 1 3 1 10 153 0 98 151 100 117 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_1_10) (fun _ => v1_3_0_10) (fun _ => v1_3_1_9) (fun _ => v0_4_1_10) (by decide)
theorem v1_3_2_9 : Floor4 α 1 3 2 9 124 :=
  floor4_step 1 3 2 9 124 60 78 100 82 0 (by decide)
    (fun _ => v0_3_2_9) (fun _ => v1_2_2_9) (fun _ => v1_3_1_9) (fun _ => v1_3_2_8) (fun _ => floor_zero _) (by decide)
theorem v1_3_3_8 : Floor4 α 1 3 3 8 112 :=
  floor4_step 1 3 3 8 112 0 69 82 75 86 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_8) (fun _ => v1_3_2_8) (fun _ => v1_3_3_7) (fun _ => v0_4_3_8) (by decide)
theorem v1_3_4_7 : Floor4 α 1 3 4 7 106 :=
  floor4_step 1 3 4 7 106 0 65 75 72 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_4_7) (fun _ => v1_3_3_7) (fun _ => v1_3_4_6) (fun _ => v0_4_4_7) (by decide)
theorem v1_3_5_6 : Floor4 α 1 3 5 6 104 :=
  floor4_step 1 3 5 6 104 49 64 72 72 0 (by decide)
    (fun _ => v0_3_5_6) (fun _ => v1_2_5_6) (fun _ => v1_3_4_6) (fun _ => v1_3_5_5) (fun _ => floor_zero _) (by decide)
theorem v1_3_6_5 : Floor4 α 1 3 6 5 104 :=
  floor4_step 1 3 6 5 104 49 64 72 72 0 (by decide)
    (fun _ => v0_3_6_5) (fun _ => v1_2_6_5) (fun _ => v1_3_5_5) (fun _ => v1_3_6_4) (fun _ => floor_zero _) (by decide)
theorem v1_3_7_4 : Floor4 α 1 3 7 4 106 :=
  floor4_step 1 3 7 4 106 0 65 72 75 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_7_4) (fun _ => v1_3_6_4) (fun _ => v1_3_7_3) (fun _ => v0_4_7_4) (by decide)
theorem v1_3_8_3 : Floor4 α 1 3 8 3 112 :=
  floor4_step 1 3 8 3 112 0 69 75 82 86 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_8_3) (fun _ => v1_3_7_3) (fun _ => v1_3_8_2) (fun _ => v0_4_8_3) (by decide)
theorem v1_3_9_2 : Floor4 α 1 3 9 2 124 :=
  floor4_step 1 3 9 2 124 60 78 82 100 0 (by decide)
    (fun _ => v0_3_9_2) (fun _ => v1_2_9_2) (fun _ => v1_3_8_2) (fun _ => v1_3_9_1) (fun _ => floor_zero _) (by decide)
theorem v1_3_10_1 : Floor4 α 1 3 10 1 153 :=
  floor4_step 1 3 10 1 153 0 98 100 151 117 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_10_1) (fun _ => v1_3_9_1) (fun _ => v1_3_10_0) (fun _ => v0_4_10_1) (by decide)
theorem v1_3_11_0 : Floor4 α 1 3 11 0 224 :=
  floor4_step 1 3 11 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_11_0) (fun _ => v1_3_10_0) (fun _ => floor_zero _) (fun _ => v0_4_11_0) (by decide)
theorem v1_4_0_10 : Floor4 α 1 4 0 10 224 :=
  floor4_step 1 4 0 10 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_0_10) (fun _ => floor_zero _) (fun _ => v1_4_0_9) (fun _ => v0_5_0_10) (by decide)
theorem v1_4_1_9 : Floor4 α 1 4 1 9 159 :=
  floor4_step 1 4 1 9 159 0 100 151 106 121 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_9) (fun _ => v1_4_0_9) (fun _ => v1_4_1_8) (fun _ => v0_5_1_9) (by decide)
theorem v1_4_2_8 : Floor4 α 1 4 2 8 134 :=
  floor4_step 1 4 2 8 134 0 82 106 91 102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_8) (fun _ => v1_4_1_8) (fun _ => v1_4_2_7) (fun _ => v0_5_2_8) (by decide)
theorem v1_4_3_7 : Floor4 α 1 4 3 7 125 :=
  floor4_step 1 4 3 7 125 0 75 91 87 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_7) (fun _ => v1_4_2_7) (fun _ => v1_4_3_6) (fun _ => v0_5_3_7) (by decide)
theorem v1_4_4_6 : Floor4 α 1 4 4 6 123 :=
  floor4_step 1 4 4 6 123 0 72 87 87 93 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_6) (fun _ => v1_4_3_6) (fun _ => v1_4_4_5) (fun _ => v0_5_4_6) (by decide)
theorem v1_4_5_5 : Floor4 α 1 4 5 5 122 :=
  floor4_step 1 4 5 5 122 54 72 87 87 0 (by decide)
    (fun _ => v0_4_5_5) (fun _ => v1_3_5_5) (fun _ => v1_4_4_5) (fun _ => v1_4_5_4) (fun _ => floor_zero _) (by decide)
theorem v1_4_6_4 : Floor4 α 1 4 6 4 123 :=
  floor4_step 1 4 6 4 123 0 72 87 87 93 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_6_4) (fun _ => v1_4_5_4) (fun _ => v1_4_6_3) (fun _ => v0_5_6_4) (by decide)
theorem v1_4_7_3 : Floor4 α 1 4 7 3 125 :=
  floor4_step 1 4 7 3 125 0 75 87 91 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_7_3) (fun _ => v1_4_6_3) (fun _ => v1_4_7_2) (fun _ => v0_5_7_3) (by decide)
theorem v1_4_8_2 : Floor4 α 1 4 8 2 134 :=
  floor4_step 1 4 8 2 134 0 82 91 106 102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_8_2) (fun _ => v1_4_7_2) (fun _ => v1_4_8_1) (fun _ => v0_5_8_2) (by decide)
theorem v1_4_9_1 : Floor4 α 1 4 9 1 159 :=
  floor4_step 1 4 9 1 159 0 100 106 151 121 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_9_1) (fun _ => v1_4_8_1) (fun _ => v1_4_9_0) (fun _ => v0_5_9_1) (by decide)
theorem v1_4_10_0 : Floor4 α 1 4 10 0 224 :=
  floor4_step 1 4 10 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_10_0) (fun _ => v1_4_9_0) (fun _ => floor_zero _) (fun _ => v0_5_10_0) (by decide)
theorem v1_5_0_9 : Floor4 α 1 5 0 9 224 :=
  floor4_step 1 5 0 9 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_9) (fun _ => floor_zero _) (fun _ => v1_5_0_8) (fun _ => v0_6_0_9) (by decide)
theorem v1_5_1_8 : Floor4 α 1 5 1 8 169 :=
  floor4_step 1 5 1 8 169 0 106 151 114 128 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_8) (fun _ => v1_5_0_8) (fun _ => v1_5_1_7) (fun _ => v0_6_1_8) (by decide)
theorem v1_5_2_7 : Floor4 α 1 5 2 7 151 :=
  floor4_step 1 5 2 7 151 0 91 114 106 114 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_7) (fun _ => v1_5_1_7) (fun _ => v1_5_2_6) (fun _ => v0_6_2_7) (by decide)
theorem v1_5_3_6 : Floor4 α 1 5 3 6 147 :=
  floor4_step 1 5 3 6 147 0 87 106 106 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_6) (fun _ => v1_5_2_6) (fun _ => v1_5_3_5) (fun _ => v0_6_3_6) (by decide)
theorem v1_5_4_5 : Floor4 α 1 5 4 5 147 :=
  floor4_step 1 5 4 5 147 0 87 106 107 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_5) (fun _ => v1_5_3_5) (fun _ => v1_5_4_4) (fun _ => v0_6_4_5) (by decide)
theorem v1_5_5_4 : Floor4 α 1 5 5 4 147 :=
  floor4_step 1 5 5 4 147 0 87 107 106 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_4) (fun _ => v1_5_4_4) (fun _ => v1_5_5_3) (fun _ => v0_6_5_4) (by decide)
theorem v1_5_6_3 : Floor4 α 1 5 6 3 147 :=
  floor4_step 1 5 6 3 147 0 87 106 106 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_3) (fun _ => v1_5_5_3) (fun _ => v1_5_6_2) (fun _ => v0_6_6_3) (by decide)
theorem v1_5_7_2 : Floor4 α 1 5 7 2 151 :=
  floor4_step 1 5 7 2 151 0 91 106 114 114 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_7_2) (fun _ => v1_5_6_2) (fun _ => v1_5_7_1) (fun _ => v0_6_7_2) (by decide)
theorem v1_5_8_1 : Floor4 α 1 5 8 1 169 :=
  floor4_step 1 5 8 1 169 0 106 114 151 128 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_8_1) (fun _ => v1_5_7_1) (fun _ => v1_5_8_0) (fun _ => v0_6_8_1) (by decide)
theorem v1_5_9_0 : Floor4 α 1 5 9 0 224 :=
  floor4_step 1 5 9 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_9_0) (fun _ => v1_5_8_0) (fun _ => floor_zero _) (fun _ => v0_6_9_0) (by decide)
theorem v1_6_0_8 : Floor4 α 1 6 0 8 224 :=
  floor4_step 1 6 0 8 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_8) (fun _ => floor_zero _) (fun _ => v1_6_0_7) (fun _ => v0_7_0_8) (by decide)
theorem v1_6_1_7 : Floor4 α 1 6 1 7 180 :=
  floor4_step 1 6 1 7 180 0 114 151 124 138 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_7) (fun _ => v1_6_0_7) (fun _ => v1_6_1_6) (fun _ => v0_7_1_7) (by decide)
theorem v1_6_2_6 : Floor4 α 1 6 2 6 171 :=
  floor4_step 1 6 2 6 171 0 106 124 122 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_6) (fun _ => v1_6_1_6) (fun _ => v1_6_2_5) (fun _ => v0_7_2_6) (by decide)
theorem v1_6_3_5 : Floor4 α 1 6 3 5 172 :=
  floor4_step 1 6 3 5 172 0 106 122 125 131 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_3_5) (fun _ => v1_6_2_5) (fun _ => v1_6_3_4) (fun _ => v0_7_3_5) (by decide)
theorem v1_6_4_4 : Floor4 α 1 6 4 4 174 :=
  floor4_step 1 6 4 4 174 0 107 125 125 132 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_4_4) (fun _ => v1_6_3_4) (fun _ => v1_6_4_3) (fun _ => v0_7_4_4) (by decide)
theorem v1_6_5_3 : Floor4 α 1 6 5 3 172 :=
  floor4_step 1 6 5 3 172 0 106 125 122 131 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_5_3) (fun _ => v1_6_4_3) (fun _ => v1_6_5_2) (fun _ => v0_7_5_3) (by decide)
theorem v1_6_6_2 : Floor4 α 1 6 6 2 171 :=
  floor4_step 1 6 6 2 171 0 106 122 124 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_6_2) (fun _ => v1_6_5_2) (fun _ => v1_6_6_1) (fun _ => v0_7_6_2) (by decide)
theorem v1_6_7_1 : Floor4 α 1 6 7 1 180 :=
  floor4_step 1 6 7 1 180 0 114 124 151 138 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_7_1) (fun _ => v1_6_6_1) (fun _ => v1_6_7_0) (fun _ => v0_7_7_1) (by decide)
theorem v1_6_8_0 : Floor4 α 1 6 8 0 224 :=
  floor4_step 1 6 8 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_8_0) (fun _ => v1_6_7_0) (fun _ => floor_zero _) (fun _ => v0_7_8_0) (by decide)
theorem v1_7_0_7 : Floor4 α 1 7 0 7 224 :=
  floor4_step 1 7 0 7 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_0_7) (fun _ => floor_zero _) (fun _ => v1_7_0_6) (fun _ => v0_8_0_7) (by decide)
theorem v1_7_1_6 : Floor4 α 1 7 1 6 193 :=
  floor4_step 1 7 1 6 193 0 124 151 134 148 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_1_6) (fun _ => v1_7_0_6) (fun _ => v1_7_1_5) (fun _ => v0_8_1_6) (by decide)
theorem v1_7_2_5 : Floor4 α 1 7 2 5 192 :=
  floor4_step 1 7 2 5 192 0 122 134 138 146 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_2_5) (fun _ => v1_7_1_5) (fun _ => v1_7_2_4) (fun _ => v0_8_2_5) (by decide)
theorem v1_7_3_4 : Floor4 α 1 7 3 4 196 :=
  floor4_step 1 7 3 4 196 0 125 138 140 150 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_3_4) (fun _ => v1_7_2_4) (fun _ => v1_7_3_3) (fun _ => v0_8_3_4) (by decide)
theorem v1_7_4_3 : Floor4 α 1 7 4 3 196 :=
  floor4_step 1 7 4 3 196 0 125 140 138 150 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_4_3) (fun _ => v1_7_3_3) (fun _ => v1_7_4_2) (fun _ => v0_8_4_3) (by decide)
theorem v1_7_5_2 : Floor4 α 1 7 5 2 192 :=
  floor4_step 1 7 5 2 192 0 122 138 134 146 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_5_2) (fun _ => v1_7_4_2) (fun _ => v1_7_5_1) (fun _ => v0_8_5_2) (by decide)
theorem v1_7_6_1 : Floor4 α 1 7 6 1 193 :=
  floor4_step 1 7 6 1 193 0 124 134 151 148 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_6_1) (fun _ => v1_7_5_1) (fun _ => v1_7_6_0) (fun _ => v0_8_6_1) (by decide)
theorem v1_7_7_0 : Floor4 α 1 7 7 0 224 :=
  floor4_step 1 7 7 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_7_0) (fun _ => v1_7_6_0) (fun _ => floor_zero _) (fun _ => v0_8_7_0) (by decide)
theorem v1_8_0_6 : Floor4 α 1 8 0 6 224 :=
  floor4_step 1 8 0 6 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_0_6) (fun _ => floor_zero _) (fun _ => v1_8_0_5) (fun _ => v0_9_0_6) (by decide)
theorem v1_8_1_5 : Floor4 α 1 8 1 5 205 :=
  floor4_step 1 8 1 5 205 0 134 151 143 158 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_1_5) (fun _ => v1_8_0_5) (fun _ => v1_8_1_4) (fun _ => v0_9_1_5) (by decide)
theorem v1_8_2_4 : Floor4 α 1 8 2 4 210 :=
  floor4_step 1 8 2 4 210 0 138 143 147 161 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_2_4) (fun _ => v1_8_1_4) (fun _ => v1_8_2_3) (fun _ => v0_9_2_4) (by decide)
theorem v1_8_3_3 : Floor4 α 1 8 3 3 212 :=
  floor4_step 1 8 3 3 212 0 140 147 147 163 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_3_3) (fun _ => v1_8_2_3) (fun _ => v1_8_3_2) (fun _ => v0_9_3_3) (by decide)
theorem v1_8_4_2 : Floor4 α 1 8 4 2 210 :=
  floor4_step 1 8 4 2 210 0 138 147 143 161 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_4_2) (fun _ => v1_8_3_2) (fun _ => v1_8_4_1) (fun _ => v0_9_4_2) (by decide)
theorem v1_8_5_1 : Floor4 α 1 8 5 1 205 :=
  floor4_step 1 8 5 1 205 0 134 143 151 158 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_5_1) (fun _ => v1_8_4_1) (fun _ => v1_8_5_0) (fun _ => v0_9_5_1) (by decide)
theorem v1_8_6_0 : Floor4 α 1 8 6 0 224 :=
  floor4_step 1 8 6 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_6_0) (fun _ => v1_8_5_0) (fun _ => floor_zero _) (fun _ => v0_9_6_0) (by decide)
theorem v1_9_0_5 : Floor4 α 1 9 0 5 224 :=
  floor4_step 1 9 0 5 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_0_5) (fun _ => floor_zero _) (fun _ => v1_9_0_4) (fun _ => v0_10_0_5) (by decide)
theorem v1_9_1_4 : Floor4 α 1 9 1 4 216 :=
  floor4_step 1 9 1 4 216 0 143 151 149 166 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_1_4) (fun _ => v1_9_0_4) (fun _ => v1_9_1_3) (fun _ => v0_10_1_4) (by decide)
theorem v1_9_2_3 : Floor4 α 1 9 2 3 220 :=
  floor4_step 1 9 2 3 220 0 147 149 151 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_2_3) (fun _ => v1_9_1_3) (fun _ => v1_9_2_2) (fun _ => v0_10_2_3) (by decide)
theorem v1_9_3_2 : Floor4 α 1 9 3 2 220 :=
  floor4_step 1 9 3 2 220 0 147 151 149 170 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_3_2) (fun _ => v1_9_2_2) (fun _ => v1_9_3_1) (fun _ => v0_10_3_2) (by decide)
theorem v1_9_4_1 : Floor4 α 1 9 4 1 216 :=
  floor4_step 1 9 4 1 216 0 143 149 151 166 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_4_1) (fun _ => v1_9_3_1) (fun _ => v1_9_4_0) (fun _ => v0_10_4_1) (by decide)
theorem v1_9_5_0 : Floor4 α 1 9 5 0 224 :=
  floor4_step 1 9 5 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_5_0) (fun _ => v1_9_4_0) (fun _ => floor_zero _) (fun _ => v0_10_5_0) (by decide)
theorem v2_0_0_12 : Floor4 α 2 0 0 12 197 :=
  floor4_step 2 0 0 12 197 0 0 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_11) (fun _ => v1_1_0_12) (by decide)
theorem v2_0_1_11 : Floor4 α 2 0 1 11 130 :=
  floor4_step 2 0 1 11 130 0 0 130 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_11) (fun _ => v2_0_1_10) (fun _ => v1_1_1_11) (by decide)
theorem v2_0_2_10 : Floor4 α 2 0 2 10 100 :=
  floor4_step 2 0 2 10 100 0 0 82 62 77 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_10) (fun _ => v2_0_2_9) (fun _ => v1_1_2_10) (by decide)
theorem v2_0_3_9 : Floor4 α 2 0 3 9 86 :=
  floor4_step 2 0 3 9 86 0 0 62 54 68 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_9) (fun _ => v2_0_3_8) (fun _ => v1_1_3_9) (by decide)
theorem v2_0_4_8 : Floor4 α 2 0 4 8 80 :=
  floor4_step 2 0 4 8 80 0 0 54 51 63 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_8) (fun _ => v2_0_4_7) (fun _ => v1_1_4_8) (by decide)
theorem v2_0_5_7 : Floor4 α 2 0 5 7 78 :=
  floor4_step 2 0 5 7 78 0 0 51 50 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_7) (fun _ => v2_0_5_6) (fun _ => v1_1_5_7) (by decide)
theorem v2_0_6_6 : Floor4 α 2 0 6 6 77 :=
  floor4_step 2 0 6 6 77 0 0 50 50 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_6) (fun _ => v2_0_6_5) (fun _ => v1_1_6_6) (by decide)
theorem v2_0_7_5 : Floor4 α 2 0 7 5 78 :=
  floor4_step 2 0 7 5 78 0 0 50 51 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_5) (fun _ => v2_0_7_4) (fun _ => v1_1_7_5) (by decide)
theorem v2_0_8_4 : Floor4 α 2 0 8 4 80 :=
  floor4_step 2 0 8 4 80 0 0 51 54 63 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_4) (fun _ => v2_0_8_3) (fun _ => v1_1_8_4) (by decide)
theorem v2_0_9_3 : Floor4 α 2 0 9 3 86 :=
  floor4_step 2 0 9 3 86 0 0 54 62 68 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_3) (fun _ => v2_0_9_2) (fun _ => v1_1_9_3) (by decide)
theorem v2_0_10_2 : Floor4 α 2 0 10 2 100 :=
  floor4_step 2 0 10 2 100 0 0 62 82 77 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_2) (fun _ => v2_0_10_1) (fun _ => v1_1_10_2) (by decide)
theorem v2_0_11_1 : Floor4 α 2 0 11 1 130 :=
  floor4_step 2 0 11 1 130 0 0 82 130 98 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_1) (fun _ => v2_0_11_0) (fun _ => v1_1_11_1) (by decide)
theorem v2_0_12_0 : Floor4 α 2 0 12 0 197 :=
  floor4_step 2 0 12 0 197 0 0 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_11_0) (fun _ => floor_zero _) (fun _ => v1_1_12_0) (by decide)
theorem v2_1_0_11 : Floor4 α 2 1 0 11 197 :=
  floor4_step 2 1 0 11 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_11) (fun _ => floor_zero _) (fun _ => v2_1_0_10) (fun _ => v1_2_0_11) (by decide)
theorem v2_1_1_10 : Floor4 α 2 1 1 10 130 :=
  floor4_step 2 1 1 10 130 0 82 130 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_10) (fun _ => v2_1_0_10) (fun _ => v2_1_1_9) (fun _ => v1_2_1_10) (by decide)
theorem v2_1_2_9 : Floor4 α 2 1 2 9 102 :=
  floor4_step 2 1 2 9 102 0 62 82 64 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_9) (fun _ => v2_1_1_9) (fun _ => v2_1_2_8) (fun _ => v1_2_2_9) (by decide)
theorem v2_1_3_8 : Floor4 α 2 1 3 8 89 :=
  floor4_step 2 1 3 8 89 0 54 64 57 69 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_8) (fun _ => v2_1_2_8) (fun _ => v2_1_3_7) (fun _ => v1_2_3_8) (by decide)
theorem v2_1_4_7 : Floor4 α 2 1 4 7 84 :=
  floor4_step 2 1 4 7 84 0 51 57 55 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_7) (fun _ => v2_1_3_7) (fun _ => v2_1_4_6) (fun _ => v1_2_4_7) (by decide)
theorem v2_1_5_6 : Floor4 α 2 1 5 6 83 :=
  floor4_step 2 1 5 6 83 0 50 55 55 64 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_6) (fun _ => v2_1_4_6) (fun _ => v2_1_5_5) (fun _ => v1_2_5_6) (by decide)
theorem v2_1_6_5 : Floor4 α 2 1 6 5 83 :=
  floor4_step 2 1 6 5 83 0 50 55 55 64 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_5) (fun _ => v2_1_5_5) (fun _ => v2_1_6_4) (fun _ => v1_2_6_5) (by decide)
theorem v2_1_7_4 : Floor4 α 2 1 7 4 84 :=
  floor4_step 2 1 7 4 84 0 51 55 57 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_4) (fun _ => v2_1_6_4) (fun _ => v2_1_7_3) (fun _ => v1_2_7_4) (by decide)
theorem v2_1_8_3 : Floor4 α 2 1 8 3 89 :=
  floor4_step 2 1 8 3 89 0 54 57 64 69 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_3) (fun _ => v2_1_7_3) (fun _ => v2_1_8_2) (fun _ => v1_2_8_3) (by decide)
theorem v2_1_9_2 : Floor4 α 2 1 9 2 102 :=
  floor4_step 2 1 9 2 102 0 62 64 82 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_2) (fun _ => v2_1_8_2) (fun _ => v2_1_9_1) (fun _ => v1_2_9_2) (by decide)
theorem v2_1_10_1 : Floor4 α 2 1 10 1 130 :=
  floor4_step 2 1 10 1 130 0 82 82 130 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_10_1) (fun _ => v2_1_9_1) (fun _ => v2_1_10_0) (fun _ => v1_2_10_1) (by decide)
theorem v2_1_11_0 : Floor4 α 2 1 11 0 197 :=
  floor4_step 2 1 11 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_11_0) (fun _ => v2_1_10_0) (fun _ => floor_zero _) (fun _ => v1_2_11_0) (by decide)
theorem v2_2_0_10 : Floor4 α 2 2 0 10 197 :=
  floor4_step 2 2 0 10 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_10) (fun _ => floor_zero _) (fun _ => v2_2_0_9) (fun _ => v1_3_0_10) (by decide)
theorem v2_2_1_9 : Floor4 α 2 2 1 9 132 :=
  floor4_step 2 2 1 9 132 0 82 130 84 100 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_9) (fun _ => v2_2_0_9) (fun _ => v2_2_1_8) (fun _ => v1_3_1_9) (by decide)
theorem v2_2_2_8 : Floor4 α 2 2 2 8 107 :=
  floor4_step 2 2 2 8 107 0 64 84 69 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_8) (fun _ => v2_2_1_8) (fun _ => v2_2_2_7) (fun _ => v1_3_2_8) (by decide)
theorem v2_2_3_7 : Floor4 α 2 2 3 7 99 :=
  floor4_step 2 2 3 7 99 0 57 69 66 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_7) (fun _ => v2_2_2_7) (fun _ => v2_2_3_6) (fun _ => v1_3_3_7) (by decide)
theorem v2_2_4_6 : Floor4 α 2 2 4 6 97 :=
  floor4_step 2 2 4 6 97 0 55 66 66 72 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_6) (fun _ => v2_2_3_6) (fun _ => v2_2_4_5) (fun _ => v1_3_4_6) (by decide)
theorem v2_2_5_5 : Floor4 α 2 2 5 5 97 :=
  floor4_step 2 2 5 5 97 0 55 66 66 72 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_5) (fun _ => v2_2_4_5) (fun _ => v2_2_5_4) (fun _ => v1_3_5_5) (by decide)
theorem v2_2_6_4 : Floor4 α 2 2 6 4 97 :=
  floor4_step 2 2 6 4 97 0 55 66 66 72 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_4) (fun _ => v2_2_5_4) (fun _ => v2_2_6_3) (fun _ => v1_3_6_4) (by decide)
theorem v2_2_7_3 : Floor4 α 2 2 7 3 99 :=
  floor4_step 2 2 7 3 99 0 57 66 69 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_3) (fun _ => v2_2_6_3) (fun _ => v2_2_7_2) (fun _ => v1_3_7_3) (by decide)
theorem v2_2_8_2 : Floor4 α 2 2 8 2 107 :=
  floor4_step 2 2 8 2 107 0 64 69 84 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_2) (fun _ => v2_2_7_2) (fun _ => v2_2_8_1) (fun _ => v1_3_8_2) (by decide)
theorem v2_2_9_1 : Floor4 α 2 2 9 1 132 :=
  floor4_step 2 2 9 1 132 0 82 84 130 100 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_9_1) (fun _ => v2_2_8_1) (fun _ => v2_2_9_0) (fun _ => v1_3_9_1) (by decide)
theorem v2_2_10_0 : Floor4 α 2 2 10 0 197 :=
  floor4_step 2 2 10 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_10_0) (fun _ => v2_2_9_0) (fun _ => floor_zero _) (fun _ => v1_3_10_0) (by decide)
theorem v2_3_0_9 : Floor4 α 2 3 0 9 197 :=
  floor4_step 2 3 0 9 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_9) (fun _ => floor_zero _) (fun _ => v2_3_0_8) (fun _ => v1_4_0_9) (by decide)
theorem v2_3_1_8 : Floor4 α 2 3 1 8 140 :=
  floor4_step 2 3 1 8 140 0 84 130 91 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_8) (fun _ => v2_3_0_8) (fun _ => v2_3_1_7) (fun _ => v1_4_1_8) (by decide)
theorem v2_3_2_7 : Floor4 α 2 3 2 7 121 :=
  floor4_step 2 3 2 7 121 0 69 91 82 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_7) (fun _ => v2_3_1_7) (fun _ => v2_3_2_6) (fun _ => v1_4_2_7) (by decide)
theorem v2_3_3_6 : Floor4 α 2 3 3 6 117 :=
  floor4_step 2 3 3 6 117 0 66 82 82 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_6) (fun _ => v2_3_2_6) (fun _ => v2_3_3_5) (fun _ => v1_4_3_6) (by decide)
theorem v2_3_4_5 : Floor4 α 2 3 4 5 118 :=
  floor4_step 2 3 4 5 118 0 66 82 84 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_5) (fun _ => v2_3_3_5) (fun _ => v2_3_4_4) (fun _ => v1_4_4_5) (by decide)
theorem v2_3_5_4 : Floor4 α 2 3 5 4 118 :=
  floor4_step 2 3 5 4 118 0 66 84 82 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_4) (fun _ => v2_3_4_4) (fun _ => v2_3_5_3) (fun _ => v1_4_5_4) (by decide)
theorem v2_3_6_3 : Floor4 α 2 3 6 3 117 :=
  floor4_step 2 3 6 3 117 0 66 82 82 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_3) (fun _ => v2_3_5_3) (fun _ => v2_3_6_2) (fun _ => v1_4_6_3) (by decide)
theorem v2_3_7_2 : Floor4 α 2 3 7 2 121 :=
  floor4_step 2 3 7 2 121 0 69 82 91 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_7_2) (fun _ => v2_3_6_2) (fun _ => v2_3_7_1) (fun _ => v1_4_7_2) (by decide)
theorem v2_3_8_1 : Floor4 α 2 3 8 1 140 :=
  floor4_step 2 3 8 1 140 0 84 91 130 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_8_1) (fun _ => v2_3_7_1) (fun _ => v2_3_8_0) (fun _ => v1_4_8_1) (by decide)
theorem v2_3_9_0 : Floor4 α 2 3 9 0 197 :=
  floor4_step 2 3 9 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_9_0) (fun _ => v2_3_8_0) (fun _ => floor_zero _) (fun _ => v1_4_9_0) (by decide)
theorem v2_4_0_8 : Floor4 α 2 4 0 8 197 :=
  floor4_step 2 4 0 8 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_8) (fun _ => floor_zero _) (fun _ => v2_4_0_7) (fun _ => v1_5_0_8) (by decide)
theorem v2_4_1_7 : Floor4 α 2 4 1 7 150 :=
  floor4_step 2 4 1 7 150 0 91 130 100 114 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_7) (fun _ => v2_4_0_7) (fun _ => v2_4_1_6) (fun _ => v1_5_1_7) (by decide)
theorem v2_4_2_6 : Floor4 α 2 4 2 6 140 :=
  floor4_step 2 4 2 6 140 0 82 100 98 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_6) (fun _ => v2_4_1_6) (fun _ => v2_4_2_5) (fun _ => v1_5_2_6) (by decide)
theorem v2_4_3_5 : Floor4 α 2 4 3 5 142 :=
  floor4_step 2 4 3 5 142 0 82 98 102 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_5) (fun _ => v2_4_2_5) (fun _ => v2_4_3_4) (fun _ => v1_5_3_5) (by decide)
theorem v2_4_4_4 : Floor4 α 2 4 4 4 144 :=
  floor4_step 2 4 4 4 144 0 84 102 102 107 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_4) (fun _ => v2_4_3_4) (fun _ => v2_4_4_3) (fun _ => v1_5_4_4) (by decide)
theorem v2_4_5_3 : Floor4 α 2 4 5 3 142 :=
  floor4_step 2 4 5 3 142 0 82 102 98 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_3) (fun _ => v2_4_4_3) (fun _ => v2_4_5_2) (fun _ => v1_5_5_3) (by decide)
theorem v2_4_6_2 : Floor4 α 2 4 6 2 140 :=
  floor4_step 2 4 6 2 140 0 82 98 100 106 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_6_2) (fun _ => v2_4_5_2) (fun _ => v2_4_6_1) (fun _ => v1_5_6_2) (by decide)
theorem v2_4_7_1 : Floor4 α 2 4 7 1 150 :=
  floor4_step 2 4 7 1 150 0 91 100 130 114 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_7_1) (fun _ => v2_4_6_1) (fun _ => v2_4_7_0) (fun _ => v1_5_7_1) (by decide)
theorem v2_4_8_0 : Floor4 α 2 4 8 0 197 :=
  floor4_step 2 4 8 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_8_0) (fun _ => v2_4_7_0) (fun _ => floor_zero _) (fun _ => v1_5_8_0) (by decide)
theorem v2_5_0_7 : Floor4 α 2 5 0 7 197 :=
  floor4_step 2 5 0 7 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_7) (fun _ => floor_zero _) (fun _ => v2_5_0_6) (fun _ => v1_6_0_7) (by decide)
theorem v2_5_1_6 : Floor4 α 2 5 1 6 163 :=
  floor4_step 2 5 1 6 163 0 100 130 111 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_6) (fun _ => v2_5_0_6) (fun _ => v2_5_1_5) (fun _ => v1_6_1_6) (by decide)
theorem v2_5_2_5 : Floor4 α 2 5 2 5 162 :=
  floor4_step 2 5 2 5 162 0 98 111 115 122 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_5) (fun _ => v2_5_1_5) (fun _ => v2_5_2_4) (fun _ => v1_6_2_5) (by decide)
theorem v2_5_3_4 : Floor4 α 2 5 3 4 166 :=
  floor4_step 2 5 3 4 166 0 102 115 117 125 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_4) (fun _ => v2_5_2_4) (fun _ => v2_5_3_3) (fun _ => v1_6_3_4) (by decide)
theorem v2_5_4_3 : Floor4 α 2 5 4 3 166 :=
  floor4_step 2 5 4 3 166 0 102 117 115 125 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_3) (fun _ => v2_5_3_3) (fun _ => v2_5_4_2) (fun _ => v1_6_4_3) (by decide)
theorem v2_5_5_2 : Floor4 α 2 5 5 2 162 :=
  floor4_step 2 5 5 2 162 0 98 115 111 122 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_2) (fun _ => v2_5_4_2) (fun _ => v2_5_5_1) (fun _ => v1_6_5_2) (by decide)
theorem v2_5_6_1 : Floor4 α 2 5 6 1 163 :=
  floor4_step 2 5 6 1 163 0 100 111 130 124 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_6_1) (fun _ => v2_5_5_1) (fun _ => v2_5_6_0) (fun _ => v1_6_6_1) (by decide)
theorem v2_5_7_0 : Floor4 α 2 5 7 0 197 :=
  floor4_step 2 5 7 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_7_0) (fun _ => v2_5_6_0) (fun _ => floor_zero _) (fun _ => v1_6_7_0) (by decide)
theorem v2_6_0_6 : Floor4 α 2 6 0 6 197 :=
  floor4_step 2 6 0 6 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_6) (fun _ => floor_zero _) (fun _ => v2_6_0_5) (fun _ => v1_7_0_6) (by decide)
theorem v2_6_1_5 : Floor4 α 2 6 1 5 176 :=
  floor4_step 2 6 1 5 176 0 111 130 120 134 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_5) (fun _ => v2_6_0_5) (fun _ => v2_6_1_4) (fun _ => v1_7_1_5) (by decide)
theorem v2_6_2_4 : Floor4 α 2 6 2 4 181 :=
  floor4_step 2 6 2 4 181 0 115 120 126 138 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_4) (fun _ => v2_6_1_4) (fun _ => v2_6_2_3) (fun _ => v1_7_2_4) (by decide)
theorem v2_6_3_3 : Floor4 α 2 6 3 3 184 :=
  floor4_step 2 6 3 3 184 0 117 126 126 140 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_3) (fun _ => v2_6_2_3) (fun _ => v2_6_3_2) (fun _ => v1_7_3_3) (by decide)
theorem v2_6_4_2 : Floor4 α 2 6 4 2 181 :=
  floor4_step 2 6 4 2 181 0 115 126 120 138 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_4_2) (fun _ => v2_6_3_2) (fun _ => v2_6_4_1) (fun _ => v1_7_4_2) (by decide)
theorem v2_6_5_1 : Floor4 α 2 6 5 1 176 :=
  floor4_step 2 6 5 1 176 0 111 120 130 134 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_5_1) (fun _ => v2_6_4_1) (fun _ => v2_6_5_0) (fun _ => v1_7_5_1) (by decide)
theorem v2_6_6_0 : Floor4 α 2 6 6 0 197 :=
  floor4_step 2 6 6 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_6_0) (fun _ => v2_6_5_0) (fun _ => floor_zero _) (fun _ => v1_7_6_0) (by decide)
theorem v2_7_0_5 : Floor4 α 2 7 0 5 197 :=
  floor4_step 2 7 0 5 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_5) (fun _ => floor_zero _) (fun _ => v2_7_0_4) (fun _ => v1_8_0_5) (by decide)
theorem v2_7_1_4 : Floor4 α 2 7 1 4 187 :=
  floor4_step 2 7 1 4 187 0 120 130 127 143 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_4) (fun _ => v2_7_0_4) (fun _ => v2_7_1_3) (fun _ => v1_8_1_4) (by decide)
theorem v2_7_2_3 : Floor4 α 2 7 2 3 193 :=
  floor4_step 2 7 2 3 193 0 126 127 130 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_2_3) (fun _ => v2_7_1_3) (fun _ => v2_7_2_2) (fun _ => v1_8_2_3) (by decide)
theorem v2_7_3_2 : Floor4 α 2 7 3 2 193 :=
  floor4_step 2 7 3 2 193 0 126 130 127 147 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_3_2) (fun _ => v2_7_2_2) (fun _ => v2_7_3_1) (fun _ => v1_8_3_2) (by decide)
theorem v2_7_4_1 : Floor4 α 2 7 4 1 187 :=
  floor4_step 2 7 4 1 187 0 120 127 130 143 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_4_1) (fun _ => v2_7_3_1) (fun _ => v2_7_4_0) (fun _ => v1_8_4_1) (by decide)
theorem v2_7_5_0 : Floor4 α 2 7 5 0 197 :=
  floor4_step 2 7 5 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_5_0) (fun _ => v2_7_4_0) (fun _ => floor_zero _) (fun _ => v1_8_5_0) (by decide)
theorem v2_8_0_4 : Floor4 α 2 8 0 4 197 :=
  floor4_step 2 8 0 4 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_4) (fun _ => floor_zero _) (fun _ => v2_8_0_3) (fun _ => v1_9_0_4) (by decide)
theorem v2_8_1_3 : Floor4 α 2 8 1 3 194 :=
  floor4_step 2 8 1 3 194 0 127 130 130 149 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_1_3) (fun _ => v2_8_0_3) (fun _ => v2_8_1_2) (fun _ => v1_9_1_3) (by decide)
theorem v2_8_2_2 : Floor4 α 2 8 2 2 197 :=
  floor4_step 2 8 2 2 197 0 130 130 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_2_2) (fun _ => v2_8_1_2) (fun _ => v2_8_2_1) (fun _ => v1_9_2_2) (by decide)
theorem v2_8_3_1 : Floor4 α 2 8 3 1 194 :=
  floor4_step 2 8 3 1 194 0 127 130 130 149 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_3_1) (fun _ => v2_8_2_1) (fun _ => v2_8_3_0) (fun _ => v1_9_3_1) (by decide)
theorem v2_8_4_0 : Floor4 α 2 8 4 0 197 :=
  floor4_step 2 8 4 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_4_0) (fun _ => v2_8_3_0) (fun _ => floor_zero _) (fun _ => v1_9_4_0) (by decide)
theorem v2_9_0_3 : Floor4 α 2 9 0 3 197 :=
  floor4_step 2 9 0 3 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_0_3) (fun _ => floor_zero _) (fun _ => v2_9_0_2) (fun _ => v1_10_0_3) (by decide)
theorem v2_9_1_2 : Floor4 α 2 9 1 2 197 :=
  floor4_step 2 9 1 2 197 0 130 130 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_1_2) (fun _ => v2_9_0_2) (fun _ => v2_9_1_1) (fun _ => v1_10_1_2) (by decide)
theorem v2_9_2_1 : Floor4 α 2 9 2 1 197 :=
  floor4_step 2 9 2 1 197 0 130 130 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_2_1) (fun _ => v2_9_1_1) (fun _ => v2_9_2_0) (fun _ => v1_10_2_1) (by decide)
theorem v2_9_3_0 : Floor4 α 2 9 3 0 197 :=
  floor4_step 2 9 3 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_3_0) (fun _ => v2_9_2_0) (fun _ => floor_zero _) (fun _ => v1_10_3_0) (by decide)
theorem v3_0_0_10 : Floor4 α 3 0 0 10 170 :=
  floor4_step 3 0 0 10 170 0 0 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_9) (fun _ => v2_1_0_10) (by decide)
theorem v3_0_1_9 : Floor4 α 3 0 1 9 108 :=
  floor4_step 3 0 1 9 108 0 0 108 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_9) (fun _ => v3_0_1_8) (fun _ => v2_1_1_9) (by decide)
theorem v3_0_2_8 : Floor4 α 3 0 2 8 84 :=
  floor4_step 3 0 2 8 84 0 0 65 51 64 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_8) (fun _ => v3_0_2_7) (fun _ => v2_1_2_8) (by decide)
theorem v3_0_3_7 : Floor4 α 3 0 3 7 77 :=
  floor4_step 3 0 3 7 77 0 0 51 49 57 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_7) (fun _ => v3_0_3_6) (fun _ => v2_1_3_7) (by decide)
theorem v3_0_4_6 : Floor4 α 3 0 4 6 75 :=
  floor4_step 3 0 4 6 75 0 0 49 49 55 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_6) (fun _ => v3_0_4_5) (fun _ => v2_1_4_6) (by decide)
theorem v3_0_5_5 : Floor4 α 3 0 5 5 75 :=
  floor4_step 3 0 5 5 75 0 0 49 49 55 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_5) (fun _ => v3_0_5_4) (fun _ => v2_1_5_5) (by decide)
theorem v3_0_6_4 : Floor4 α 3 0 6 4 75 :=
  floor4_step 3 0 6 4 75 0 0 49 49 55 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_4) (fun _ => v3_0_6_3) (fun _ => v2_1_6_4) (by decide)
theorem v3_0_7_3 : Floor4 α 3 0 7 3 77 :=
  floor4_step 3 0 7 3 77 0 0 49 51 57 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_3) (fun _ => v3_0_7_2) (fun _ => v2_1_7_3) (by decide)
theorem v3_0_8_2 : Floor4 α 3 0 8 2 84 :=
  floor4_step 3 0 8 2 84 0 0 51 65 64 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_2) (fun _ => v3_0_8_1) (fun _ => v2_1_8_2) (by decide)
theorem v3_0_9_1 : Floor4 α 3 0 9 1 108 :=
  floor4_step 3 0 9 1 108 0 0 65 108 82 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_1) (fun _ => v3_0_9_0) (fun _ => v2_1_9_1) (by decide)
theorem v3_0_10_0 : Floor4 α 3 0 10 0 170 :=
  floor4_step 3 0 10 0 170 0 0 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_9_0) (fun _ => floor_zero _) (fun _ => v2_1_10_0) (by decide)
theorem v3_1_0_9 : Floor4 α 3 1 0 9 170 :=
  floor4_step 3 1 0 9 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_9) (fun _ => floor_zero _) (fun _ => v3_1_0_8) (fun _ => v2_2_0_9) (by decide)
theorem v3_1_1_8 : Floor4 α 3 1 1 8 112 :=
  floor4_step 3 1 1 8 112 0 65 108 69 84 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_8) (fun _ => v3_1_0_8) (fun _ => v3_1_1_7) (fun _ => v2_2_1_8) (by decide)
theorem v3_1_2_7 : Floor4 α 3 1 2 7 93 :=
  floor4_step 3 1 2 7 93 0 51 69 59 69 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_7) (fun _ => v3_1_1_7) (fun _ => v3_1_2_6) (fun _ => v2_2_2_7) (by decide)
theorem v3_1_3_6 : Floor4 α 3 1 3 6 90 :=
  floor4_step 3 1 3 6 90 0 49 59 60 66 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_6) (fun _ => v3_1_2_6) (fun _ => v3_1_3_5) (fun _ => v2_2_3_6) (by decide)
theorem v3_1_4_5 : Floor4 α 3 1 4 5 91 :=
  floor4_step 3 1 4 5 91 0 49 60 62 66 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_5) (fun _ => v3_1_3_5) (fun _ => v3_1_4_4) (fun _ => v2_2_4_5) (by decide)
theorem v3_1_5_4 : Floor4 α 3 1 5 4 91 :=
  floor4_step 3 1 5 4 91 0 49 62 60 66 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_4) (fun _ => v3_1_4_4) (fun _ => v3_1_5_3) (fun _ => v2_2_5_4) (by decide)
theorem v3_1_6_3 : Floor4 α 3 1 6 3 90 :=
  floor4_step 3 1 6 3 90 0 49 60 59 66 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_3) (fun _ => v3_1_5_3) (fun _ => v3_1_6_2) (fun _ => v2_2_6_3) (by decide)
theorem v3_1_7_2 : Floor4 α 3 1 7 2 93 :=
  floor4_step 3 1 7 2 93 0 51 59 69 69 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_2) (fun _ => v3_1_6_2) (fun _ => v3_1_7_1) (fun _ => v2_2_7_2) (by decide)
theorem v3_1_8_1 : Floor4 α 3 1 8 1 112 :=
  floor4_step 3 1 8 1 112 0 65 69 108 84 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_8_1) (fun _ => v3_1_7_1) (fun _ => v3_1_8_0) (fun _ => v2_2_8_1) (by decide)
theorem v3_1_9_0 : Floor4 α 3 1 9 0 170 :=
  floor4_step 3 1 9 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_9_0) (fun _ => v3_1_8_0) (fun _ => floor_zero _) (fun _ => v2_2_9_0) (by decide)
theorem v3_2_0_8 : Floor4 α 3 2 0 8 170 :=
  floor4_step 3 2 0 8 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_8) (fun _ => floor_zero _) (fun _ => v3_2_0_7) (fun _ => v2_3_0_8) (by decide)
theorem v3_2_1_7 : Floor4 α 3 2 1 7 122 :=
  floor4_step 3 2 1 7 122 0 69 108 78 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_7) (fun _ => v3_2_0_7) (fun _ => v3_2_1_6) (fun _ => v2_3_1_7) (by decide)
theorem v3_2_2_6 : Floor4 α 3 2 2 6 111 :=
  floor4_step 3 2 2 6 111 0 59 78 75 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_6) (fun _ => v3_2_1_6) (fun _ => v3_2_2_5) (fun _ => v2_3_2_6) (by decide)
theorem v3_2_3_5 : Floor4 α 3 2 3 5 112 :=
  floor4_step 3 2 3 5 112 0 60 75 79 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_5) (fun _ => v3_2_2_5) (fun _ => v3_2_3_4) (fun _ => v2_3_3_5) (by decide)
theorem v3_2_4_4 : Floor4 α 3 2 4 4 115 :=
  floor4_step 3 2 4 4 115 0 62 79 79 84 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_4) (fun _ => v3_2_3_4) (fun _ => v3_2_4_3) (fun _ => v2_3_4_4) (by decide)
theorem v3_2_5_3 : Floor4 α 3 2 5 3 112 :=
  floor4_step 3 2 5 3 112 0 60 79 75 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_3) (fun _ => v3_2_4_3) (fun _ => v3_2_5_2) (fun _ => v2_3_5_3) (by decide)
theorem v3_2_6_2 : Floor4 α 3 2 6 2 111 :=
  floor4_step 3 2 6 2 111 0 59 75 78 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_2) (fun _ => v3_2_5_2) (fun _ => v3_2_6_1) (fun _ => v2_3_6_2) (by decide)
theorem v3_2_7_1 : Floor4 α 3 2 7 1 122 :=
  floor4_step 3 2 7 1 122 0 69 78 108 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_7_1) (fun _ => v3_2_6_1) (fun _ => v3_2_7_0) (fun _ => v2_3_7_1) (by decide)
theorem v3_2_8_0 : Floor4 α 3 2 8 0 170 :=
  floor4_step 3 2 8 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_8_0) (fun _ => v3_2_7_0) (fun _ => floor_zero _) (fun _ => v2_3_8_0) (by decide)
theorem v3_3_0_7 : Floor4 α 3 3 0 7 170 :=
  floor4_step 3 3 0 7 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_7) (fun _ => floor_zero _) (fun _ => v3_3_0_6) (fun _ => v2_4_0_7) (by decide)
theorem v3_3_1_6 : Floor4 α 3 3 1 6 134 :=
  floor4_step 3 3 1 6 134 0 78 108 88 100 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_6) (fun _ => v3_3_0_6) (fun _ => v3_3_1_5) (fun _ => v2_4_1_6) (by decide)
theorem v3_3_2_5 : Floor4 α 3 3 2 5 132 :=
  floor4_step 3 3 2 5 132 0 75 88 91 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_5) (fun _ => v3_3_1_5) (fun _ => v3_3_2_4) (fun _ => v2_4_2_5) (by decide)
theorem v3_3_3_4 : Floor4 α 3 3 3 4 137 :=
  floor4_step 3 3 3 4 137 0 79 91 94 102 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_4) (fun _ => v3_3_2_4) (fun _ => v3_3_3_3) (fun _ => v2_4_3_4) (by decide)
theorem v3_3_4_3 : Floor4 α 3 3 4 3 137 :=
  floor4_step 3 3 4 3 137 0 79 94 91 102 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_3) (fun _ => v3_3_3_3) (fun _ => v3_3_4_2) (fun _ => v2_4_4_3) (by decide)
theorem v3_3_5_2 : Floor4 α 3 3 5 2 132 :=
  floor4_step 3 3 5 2 132 0 75 91 88 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_5_2) (fun _ => v3_3_4_2) (fun _ => v3_3_5_1) (fun _ => v2_4_5_2) (by decide)
theorem v3_3_6_1 : Floor4 α 3 3 6 1 134 :=
  floor4_step 3 3 6 1 134 0 78 88 108 100 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_6_1) (fun _ => v3_3_5_1) (fun _ => v3_3_6_0) (fun _ => v2_4_6_1) (by decide)
theorem v3_3_7_0 : Floor4 α 3 3 7 0 170 :=
  floor4_step 3 3 7 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_7_0) (fun _ => v3_3_6_0) (fun _ => floor_zero _) (fun _ => v2_4_7_0) (by decide)
theorem v3_4_0_6 : Floor4 α 3 4 0 6 170 :=
  floor4_step 3 4 0 6 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_6) (fun _ => floor_zero _) (fun _ => v3_4_0_5) (fun _ => v2_5_0_6) (by decide)
theorem v3_4_1_5 : Floor4 α 3 4 1 5 147 :=
  floor4_step 3 4 1 5 147 0 88 108 98 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_5) (fun _ => v3_4_0_5) (fun _ => v3_4_1_4) (fun _ => v2_5_1_5) (by decide)
theorem v3_4_2_4 : Floor4 α 3 4 2 4 152 :=
  floor4_step 3 4 2 4 152 0 91 98 103 115 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_4) (fun _ => v3_4_1_4) (fun _ => v3_4_2_3) (fun _ => v2_5_2_4) (by decide)
theorem v3_4_3_3 : Floor4 α 3 4 3 3 155 :=
  floor4_step 3 4 3 3 155 0 94 103 103 117 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_3) (fun _ => v3_4_2_3) (fun _ => v3_4_3_2) (fun _ => v2_5_3_3) (by decide)
theorem v3_4_4_2 : Floor4 α 3 4 4 2 152 :=
  floor4_step 3 4 4 2 152 0 91 103 98 115 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_4_2) (fun _ => v3_4_3_2) (fun _ => v3_4_4_1) (fun _ => v2_5_4_2) (by decide)
theorem v3_4_5_1 : Floor4 α 3 4 5 1 147 :=
  floor4_step 3 4 5 1 147 0 88 98 108 111 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_5_1) (fun _ => v3_4_4_1) (fun _ => v3_4_5_0) (fun _ => v2_5_5_1) (by decide)
theorem v3_4_6_0 : Floor4 α 3 4 6 0 170 :=
  floor4_step 3 4 6 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_6_0) (fun _ => v3_4_5_0) (fun _ => floor_zero _) (fun _ => v2_5_6_0) (by decide)
theorem v3_5_0_5 : Floor4 α 3 5 0 5 170 :=
  floor4_step 3 5 0 5 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_5) (fun _ => floor_zero _) (fun _ => v3_5_0_4) (fun _ => v2_6_0_5) (by decide)
theorem v3_5_1_4 : Floor4 α 3 5 1 4 158 :=
  floor4_step 3 5 1 4 158 0 98 108 105 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_4) (fun _ => v3_5_0_4) (fun _ => v3_5_1_3) (fun _ => v2_6_1_4) (by decide)
theorem v3_5_2_3 : Floor4 α 3 5 2 3 165 :=
  floor4_step 3 5 2 3 165 0 103 105 108 126 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_3) (fun _ => v3_5_1_3) (fun _ => v3_5_2_2) (fun _ => v2_6_2_3) (by decide)
theorem v3_5_3_2 : Floor4 α 3 5 3 2 165 :=
  floor4_step 3 5 3 2 165 0 103 108 105 126 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_2) (fun _ => v3_5_2_2) (fun _ => v3_5_3_1) (fun _ => v2_6_3_2) (by decide)
theorem v3_5_4_1 : Floor4 α 3 5 4 1 158 :=
  floor4_step 3 5 4 1 158 0 98 105 108 120 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_4_1) (fun _ => v3_5_3_1) (fun _ => v3_5_4_0) (fun _ => v2_6_4_1) (by decide)
theorem v3_5_5_0 : Floor4 α 3 5 5 0 170 :=
  floor4_step 3 5 5 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_5_0) (fun _ => v3_5_4_0) (fun _ => floor_zero _) (fun _ => v2_6_5_0) (by decide)
theorem v3_6_0_4 : Floor4 α 3 6 0 4 170 :=
  floor4_step 3 6 0 4 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_4) (fun _ => floor_zero _) (fun _ => v3_6_0_3) (fun _ => v2_7_0_4) (by decide)
theorem v3_6_1_3 : Floor4 α 3 6 1 3 166 :=
  floor4_step 3 6 1 3 166 0 105 108 108 127 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_3) (fun _ => v3_6_0_3) (fun _ => v3_6_1_2) (fun _ => v2_7_1_3) (by decide)
theorem v3_6_2_2 : Floor4 α 3 6 2 2 170 :=
  floor4_step 3 6 2 2 170 0 108 108 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_2_2) (fun _ => v3_6_1_2) (fun _ => v3_6_2_1) (fun _ => v2_7_2_2) (by decide)
theorem v3_6_3_1 : Floor4 α 3 6 3 1 166 :=
  floor4_step 3 6 3 1 166 0 105 108 108 127 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_3_1) (fun _ => v3_6_2_1) (fun _ => v3_6_3_0) (fun _ => v2_7_3_1) (by decide)
theorem v3_6_4_0 : Floor4 α 3 6 4 0 170 :=
  floor4_step 3 6 4 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_4_0) (fun _ => v3_6_3_0) (fun _ => floor_zero _) (fun _ => v2_7_4_0) (by decide)
theorem v3_7_0_3 : Floor4 α 3 7 0 3 170 :=
  floor4_step 3 7 0 3 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_0_3) (fun _ => floor_zero _) (fun _ => v3_7_0_2) (fun _ => v2_8_0_3) (by decide)
theorem v3_7_1_2 : Floor4 α 3 7 1 2 170 :=
  floor4_step 3 7 1 2 170 0 108 108 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_1_2) (fun _ => v3_7_0_2) (fun _ => v3_7_1_1) (fun _ => v2_8_1_2) (by decide)
theorem v3_7_2_1 : Floor4 α 3 7 2 1 170 :=
  floor4_step 3 7 2 1 170 0 108 108 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_2_1) (fun _ => v3_7_1_1) (fun _ => v3_7_2_0) (fun _ => v2_8_2_1) (by decide)
theorem v3_7_3_0 : Floor4 α 3 7 3 0 170 :=
  floor4_step 3 7 3 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_3_0) (fun _ => v3_7_2_0) (fun _ => floor_zero _) (fun _ => v2_8_3_0) (by decide)
theorem v3_8_0_2 : Floor4 α 3 8 0 2 170 :=
  floor4_step 3 8 0 2 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_0_2) (fun _ => floor_zero _) (fun _ => v3_8_0_1) (fun _ => v2_9_0_2) (by decide)
theorem v3_8_1_1 : Floor4 α 3 8 1 1 170 :=
  floor4_step 3 8 1 1 170 0 108 108 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_1_1) (fun _ => v3_8_0_1) (fun _ => v3_8_1_0) (fun _ => v2_9_1_1) (by decide)
theorem v3_8_2_0 : Floor4 α 3 8 2 0 170 :=
  floor4_step 3 8 2 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_2_0) (fun _ => v3_8_1_0) (fun _ => floor_zero _) (fun _ => v2_9_2_0) (by decide)
theorem v3_9_0_1 : Floor4 α 3 9 0 1 170 :=
  floor4_step 3 9 0 1 170 0 108 0 108 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_8_0_1) (fun _ => floor_zero _) (fun _ => v3_9_0_0) (fun _ => v2_10_0_1) (by decide)
theorem v3_9_1_0 : Floor4 α 3 9 1 0 170 :=
  floor4_step 3 9 1 0 170 0 108 108 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_8_1_0) (fun _ => v3_9_0_0) (fun _ => floor_zero _) (fun _ => v2_10_1_0) (by decide)
theorem v4_0_0_8 : Floor4 α 4 0 0 8 142 :=
  floor4_step 4 0 0 8 142 0 0 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_7) (fun _ => v3_1_0_8) (by decide)
theorem v4_0_1_7 : Floor4 α 4 0 1 7 95 :=
  floor4_step 4 0 1 7 95 0 0 87 57 69 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_7) (fun _ => v4_0_1_6) (fun _ => v3_1_1_7) (by decide)
theorem v4_0_2_6 : Floor4 α 4 0 2 6 83 :=
  floor4_step 4 0 2 6 83 0 0 57 53 59 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_6) (fun _ => v4_0_2_5) (fun _ => v3_1_2_6) (by decide)
theorem v4_0_3_5 : Floor4 α 4 0 3 5 85 :=
  floor4_step 4 0 3 5 85 0 0 53 58 60 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_5) (fun _ => v4_0_3_4) (fun _ => v3_1_3_5) (by decide)
theorem v4_0_4_4 : Floor4 α 4 0 4 4 88 :=
  floor4_step 4 0 4 4 88 0 0 58 58 62 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_4) (fun _ => v4_0_4_3) (fun _ => v3_1_4_4) (by decide)
theorem v4_0_5_3 : Floor4 α 4 0 5 3 85 :=
  floor4_step 4 0 5 3 85 0 0 58 53 60 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_3) (fun _ => v4_0_5_2) (fun _ => v3_1_5_3) (by decide)
theorem v4_0_6_2 : Floor4 α 4 0 6 2 83 :=
  floor4_step 4 0 6 2 83 0 0 53 57 59 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_2) (fun _ => v4_0_6_1) (fun _ => v3_1_6_2) (by decide)
theorem v4_0_7_1 : Floor4 α 4 0 7 1 95 :=
  floor4_step 4 0 7 1 95 0 0 57 87 69 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_1) (fun _ => v4_0_7_0) (fun _ => v3_1_7_1) (by decide)
theorem v4_0_8_0 : Floor4 α 4 0 8 0 142 :=
  floor4_step 4 0 8 0 142 0 0 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_7_0) (fun _ => floor_zero _) (fun _ => v3_1_8_0) (by decide)
theorem v4_1_0_7 : Floor4 α 4 1 0 7 142 :=
  floor4_step 4 1 0 7 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_7) (fun _ => floor_zero _) (fun _ => v4_1_0_6) (fun _ => v3_2_0_7) (by decide)
theorem v4_1_1_6 : Floor4 α 4 1 1 6 107 :=
  floor4_step 4 1 1 6 107 0 57 87 67 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_6) (fun _ => v4_1_0_6) (fun _ => v4_1_1_5) (fun _ => v3_2_1_6) (by decide)
theorem v4_1_2_5 : Floor4 α 4 1 2 5 103 :=
  floor4_step 4 1 2 5 103 0 53 67 69 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_5) (fun _ => v4_1_1_5) (fun _ => v4_1_2_4) (fun _ => v3_2_2_5) (by decide)
theorem v4_1_3_4 : Floor4 α 4 1 3 4 109 :=
  floor4_step 4 1 3 4 109 0 58 69 73 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_4) (fun _ => v4_1_2_4) (fun _ => v4_1_3_3) (fun _ => v3_2_3_4) (by decide)
theorem v4_1_4_3 : Floor4 α 4 1 4 3 109 :=
  floor4_step 4 1 4 3 109 0 58 73 69 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_3) (fun _ => v4_1_3_3) (fun _ => v4_1_4_2) (fun _ => v3_2_4_3) (by decide)
theorem v4_1_5_2 : Floor4 α 4 1 5 2 103 :=
  floor4_step 4 1 5 2 103 0 53 69 67 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_2) (fun _ => v4_1_4_2) (fun _ => v4_1_5_1) (fun _ => v3_2_5_2) (by decide)
theorem v4_1_6_1 : Floor4 α 4 1 6 1 107 :=
  floor4_step 4 1 6 1 107 0 57 67 87 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_6_1) (fun _ => v4_1_5_1) (fun _ => v4_1_6_0) (fun _ => v3_2_6_1) (by decide)
theorem v4_1_7_0 : Floor4 α 4 1 7 0 142 :=
  floor4_step 4 1 7 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_7_0) (fun _ => v4_1_6_0) (fun _ => floor_zero _) (fun _ => v3_2_7_0) (by decide)
theorem v4_2_0_6 : Floor4 α 4 2 0 6 142 :=
  floor4_step 4 2 0 6 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_6) (fun _ => floor_zero _) (fun _ => v4_2_0_5) (fun _ => v3_3_0_6) (by decide)
theorem v4_2_1_5 : Floor4 α 4 2 1 5 120 :=
  floor4_step 4 2 1 5 120 0 67 87 77 88 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_5) (fun _ => v4_2_0_5) (fun _ => v4_2_1_4) (fun _ => v3_3_1_5) (by decide)
theorem v4_2_2_4 : Floor4 α 4 2 2 4 123 :=
  floor4_step 4 2 2 4 123 0 69 77 81 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_4) (fun _ => v4_2_1_4) (fun _ => v4_2_2_3) (fun _ => v3_3_2_4) (by decide)
theorem v4_2_3_3 : Floor4 α 4 2 3 3 126 :=
  floor4_step 4 2 3 3 126 0 73 81 81 94 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_3) (fun _ => v4_2_2_3) (fun _ => v4_2_3_2) (fun _ => v3_3_3_3) (by decide)
theorem v4_2_4_2 : Floor4 α 4 2 4 2 123 :=
  floor4_step 4 2 4 2 123 0 69 81 77 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_2) (fun _ => v4_2_3_2) (fun _ => v4_2_4_1) (fun _ => v3_3_4_2) (by decide)
theorem v4_2_5_1 : Floor4 α 4 2 5 1 120 :=
  floor4_step 4 2 5 1 120 0 67 77 87 88 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_5_1) (fun _ => v4_2_4_1) (fun _ => v4_2_5_0) (fun _ => v3_3_5_1) (by decide)
theorem v4_2_6_0 : Floor4 α 4 2 6 0 142 :=
  floor4_step 4 2 6 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_6_0) (fun _ => v4_2_5_0) (fun _ => floor_zero _) (fun _ => v3_3_6_0) (by decide)
theorem v4_3_0_5 : Floor4 α 4 3 0 5 142 :=
  floor4_step 4 3 0 5 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_5) (fun _ => floor_zero _) (fun _ => v4_3_0_4) (fun _ => v3_4_0_5) (by decide)
theorem v4_3_1_4 : Floor4 α 4 3 1 4 131 :=
  floor4_step 4 3 1 4 131 0 77 87 83 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_4) (fun _ => v4_3_0_4) (fun _ => v4_3_1_3) (fun _ => v3_4_1_4) (by decide)
theorem v4_3_2_3 : Floor4 α 4 3 2 3 136 :=
  floor4_step 4 3 2 3 136 0 81 83 87 103 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_3) (fun _ => v4_3_1_3) (fun _ => v4_3_2_2) (fun _ => v3_4_2_3) (by decide)
theorem v4_3_3_2 : Floor4 α 4 3 3 2 136 :=
  floor4_step 4 3 3 2 136 0 81 87 83 103 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_3_2) (fun _ => v4_3_2_2) (fun _ => v4_3_3_1) (fun _ => v3_4_3_2) (by decide)
theorem v4_3_4_1 : Floor4 α 4 3 4 1 131 :=
  floor4_step 4 3 4 1 131 0 77 83 87 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_4_1) (fun _ => v4_3_3_1) (fun _ => v4_3_4_0) (fun _ => v3_4_4_1) (by decide)
theorem v4_3_5_0 : Floor4 α 4 3 5 0 142 :=
  floor4_step 4 3 5 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_5_0) (fun _ => v4_3_4_0) (fun _ => floor_zero _) (fun _ => v3_4_5_0) (by decide)
theorem v4_4_0_4 : Floor4 α 4 4 0 4 142 :=
  floor4_step 4 4 0 4 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_4) (fun _ => floor_zero _) (fun _ => v4_4_0_3) (fun _ => v3_5_0_4) (by decide)
theorem v4_4_1_3 : Floor4 α 4 4 1 3 139 :=
  floor4_step 4 4 1 3 139 0 83 87 87 105 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_3) (fun _ => v4_4_0_3) (fun _ => v4_4_1_2) (fun _ => v3_5_1_3) (by decide)
theorem v4_4_2_2 : Floor4 α 4 4 2 2 142 :=
  floor4_step 4 4 2 2 142 0 87 87 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_2_2) (fun _ => v4_4_1_2) (fun _ => v4_4_2_1) (fun _ => v3_5_2_2) (by decide)
theorem v4_4_3_1 : Floor4 α 4 4 3 1 139 :=
  floor4_step 4 4 3 1 139 0 83 87 87 105 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_3_1) (fun _ => v4_4_2_1) (fun _ => v4_4_3_0) (fun _ => v3_5_3_1) (by decide)
theorem v4_4_4_0 : Floor4 α 4 4 4 0 142 :=
  floor4_step 4 4 4 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_4_0) (fun _ => v4_4_3_0) (fun _ => floor_zero _) (fun _ => v3_5_4_0) (by decide)
theorem v4_5_0_3 : Floor4 α 4 5 0 3 142 :=
  floor4_step 4 5 0 3 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_3) (fun _ => floor_zero _) (fun _ => v4_5_0_2) (fun _ => v3_6_0_3) (by decide)
theorem v4_5_1_2 : Floor4 α 4 5 1 2 142 :=
  floor4_step 4 5 1 2 142 0 87 87 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_2) (fun _ => v4_5_0_2) (fun _ => v4_5_1_1) (fun _ => v3_6_1_2) (by decide)
theorem v4_5_2_1 : Floor4 α 4 5 2 1 142 :=
  floor4_step 4 5 2 1 142 0 87 87 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_2_1) (fun _ => v4_5_1_1) (fun _ => v4_5_2_0) (fun _ => v3_6_2_1) (by decide)
theorem v4_5_3_0 : Floor4 α 4 5 3 0 142 :=
  floor4_step 4 5 3 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_3_0) (fun _ => v4_5_2_0) (fun _ => floor_zero _) (fun _ => v3_6_3_0) (by decide)
theorem v4_6_0_2 : Floor4 α 4 6 0 2 142 :=
  floor4_step 4 6 0 2 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_0_2) (fun _ => floor_zero _) (fun _ => v4_6_0_1) (fun _ => v3_7_0_2) (by decide)
theorem v4_6_1_1 : Floor4 α 4 6 1 1 142 :=
  floor4_step 4 6 1 1 142 0 87 87 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_1_1) (fun _ => v4_6_0_1) (fun _ => v4_6_1_0) (fun _ => v3_7_1_1) (by decide)
theorem v4_6_2_0 : Floor4 α 4 6 2 0 142 :=
  floor4_step 4 6 2 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_2_0) (fun _ => v4_6_1_0) (fun _ => floor_zero _) (fun _ => v3_7_2_0) (by decide)
theorem v4_7_0_1 : Floor4 α 4 7 0 1 142 :=
  floor4_step 4 7 0 1 142 0 87 0 87 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_0_1) (fun _ => floor_zero _) (fun _ => v4_7_0_0) (fun _ => v3_8_0_1) (by decide)
theorem v4_7_1_0 : Floor4 α 4 7 1 0 142 :=
  floor4_step 4 7 1 0 142 0 87 87 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_1_0) (fun _ => v4_7_0_0) (fun _ => floor_zero _) (fun _ => v3_8_1_0) (by decide)
theorem v4_8_0_0 : Floor4 α 4 8 0 0 142 :=
  floor4_step 4 8 0 0 142 0 87 0 0 108 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_9_0_0) (by decide)
theorem v5_0_0_6 : Floor4 α 5 0 0 6 116 :=
  floor4_step 5 0 0 6 116 0 0 0 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_5) (fun _ => v4_1_0_6) (by decide)
theorem v5_0_1_5 : Floor4 α 5 0 1 5 93 :=
  floor4_step 5 0 1 5 93 0 0 67 57 67 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_5) (fun _ => v5_0_1_4) (fun _ => v4_1_1_5) (by decide)
theorem v5_0_2_4 : Floor4 α 5 0 2 4 96 :=
  floor4_step 5 0 2 4 96 0 0 57 62 69 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_4) (fun _ => v5_0_2_3) (fun _ => v4_1_2_4) (by decide)
theorem v5_0_3_3 : Floor4 α 5 0 3 3 101 :=
  floor4_step 5 0 3 3 101 0 0 62 62 73 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_3) (fun _ => v5_0_3_2) (fun _ => v4_1_3_3) (by decide)
theorem v5_0_4_2 : Floor4 α 5 0 4 2 96 :=
  floor4_step 5 0 4 2 96 0 0 62 57 69 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_2) (fun _ => v5_0_4_1) (fun _ => v4_1_4_2) (by decide)
theorem v5_0_5_1 : Floor4 α 5 0 5 1 93 :=
  floor4_step 5 0 5 1 93 0 0 57 67 67 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_1) (fun _ => v5_0_5_0) (fun _ => v4_1_5_1) (by decide)
theorem v5_0_6_0 : Floor4 α 5 0 6 0 116 :=
  floor4_step 5 0 6 0 116 0 0 67 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_5_0) (fun _ => floor_zero _) (fun _ => v4_1_6_0) (by decide)
theorem v5_1_0_5 : Floor4 α 5 1 0 5 116 :=
  floor4_step 5 1 0 5 116 0 67 0 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_5) (fun _ => floor_zero _) (fun _ => v5_1_0_4) (fun _ => v4_2_0_5) (by decide)
theorem v5_1_1_4 : Floor4 α 5 1 1 4 105 :=
  floor4_step 5 1 1 4 105 0 57 67 64 77 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_4) (fun _ => v5_1_0_4) (fun _ => v5_1_1_3) (fun _ => v4_2_1_4) (by decide)
theorem v5_1_2_3 : Floor4 α 5 1 2 3 110 :=
  floor4_step 5 1 2 3 110 0 62 64 67 81 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_3) (fun _ => v5_1_1_3) (fun _ => v5_1_2_2) (fun _ => v4_2_2_3) (by decide)
theorem v5_1_3_2 : Floor4 α 5 1 3 2 110 :=
  floor4_step 5 1 3 2 110 0 62 67 64 81 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_2) (fun _ => v5_1_2_2) (fun _ => v5_1_3_1) (fun _ => v4_2_3_2) (by decide)
theorem v5_1_4_1 : Floor4 α 5 1 4 1 105 :=
  floor4_step 5 1 4 1 105 0 57 64 67 77 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_4_1) (fun _ => v5_1_3_1) (fun _ => v5_1_4_0) (fun _ => v4_2_4_1) (by decide)
theorem v5_1_5_0 : Floor4 α 5 1 5 0 116 :=
  floor4_step 5 1 5 0 116 0 67 67 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_5_0) (fun _ => v5_1_4_0) (fun _ => floor_zero _) (fun _ => v4_2_5_0) (by decide)
theorem v5_2_0_4 : Floor4 α 5 2 0 4 116 :=
  floor4_step 5 2 0 4 116 0 67 0 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_4) (fun _ => floor_zero _) (fun _ => v5_2_0_3) (fun _ => v4_3_0_4) (by decide)
theorem v5_2_1_3 : Floor4 α 5 2 1 3 112 :=
  floor4_step 5 2 1 3 112 0 64 67 67 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_3) (fun _ => v5_2_0_3) (fun _ => v5_2_1_2) (fun _ => v4_3_1_3) (by decide)
theorem v5_2_2_2 : Floor4 α 5 2 2 2 116 :=
  floor4_step 5 2 2 2 116 0 67 67 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_2) (fun _ => v5_2_1_2) (fun _ => v5_2_2_1) (fun _ => v4_3_2_2) (by decide)
theorem v5_2_3_1 : Floor4 α 5 2 3 1 112 :=
  floor4_step 5 2 3 1 112 0 64 67 67 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_3_1) (fun _ => v5_2_2_1) (fun _ => v5_2_3_0) (fun _ => v4_3_3_1) (by decide)
theorem v5_2_4_0 : Floor4 α 5 2 4 0 116 :=
  floor4_step 5 2 4 0 116 0 67 67 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_4_0) (fun _ => v5_2_3_0) (fun _ => floor_zero _) (fun _ => v4_3_4_0) (by decide)
theorem v5_3_0_3 : Floor4 α 5 3 0 3 116 :=
  floor4_step 5 3 0 3 116 0 67 0 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_3) (fun _ => floor_zero _) (fun _ => v5_3_0_2) (fun _ => v4_4_0_3) (by decide)
theorem v5_3_1_2 : Floor4 α 5 3 1 2 116 :=
  floor4_step 5 3 1 2 116 0 67 67 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_1_2) (fun _ => v5_3_0_2) (fun _ => v5_3_1_1) (fun _ => v4_4_1_2) (by decide)
theorem v5_3_2_1 : Floor4 α 5 3 2 1 116 :=
  floor4_step 5 3 2 1 116 0 67 67 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_2_1) (fun _ => v5_3_1_1) (fun _ => v5_3_2_0) (fun _ => v4_4_2_1) (by decide)
theorem v5_3_3_0 : Floor4 α 5 3 3 0 116 :=
  floor4_step 5 3 3 0 116 0 67 67 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_3_0) (fun _ => v5_3_2_0) (fun _ => floor_zero _) (fun _ => v4_4_3_0) (by decide)
theorem v5_4_0_2 : Floor4 α 5 4 0 2 116 :=
  floor4_step 5 4 0 2 116 0 67 0 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_0_2) (fun _ => floor_zero _) (fun _ => v5_4_0_1) (fun _ => v4_5_0_2) (by decide)
theorem v5_4_1_1 : Floor4 α 5 4 1 1 116 :=
  floor4_step 5 4 1 1 116 0 67 67 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_1_1) (fun _ => v5_4_0_1) (fun _ => v5_4_1_0) (fun _ => v4_5_1_1) (by decide)
theorem v5_4_2_0 : Floor4 α 5 4 2 0 116 :=
  floor4_step 5 4 2 0 116 0 67 67 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_2_0) (fun _ => v5_4_1_0) (fun _ => floor_zero _) (fun _ => v4_5_2_0) (by decide)
theorem v5_5_0_1 : Floor4 α 5 5 0 1 116 :=
  floor4_step 5 5 0 1 116 0 67 0 67 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_0_1) (fun _ => floor_zero _) (fun _ => v5_5_0_0) (fun _ => v4_6_0_1) (by decide)
theorem v5_5_1_0 : Floor4 α 5 5 1 0 116 :=
  floor4_step 5 5 1 0 116 0 67 67 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_1_0) (fun _ => v5_5_0_0) (fun _ => floor_zero _) (fun _ => v4_6_1_0) (by decide)
theorem v5_6_0_0 : Floor4 α 5 6 0 0 116 :=
  floor4_step 5 6 0 0 116 0 67 0 0 87 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_7_0_0) (by decide)
theorem v6_0_0_4 : Floor4 α 6 0 0 4 92 :=
  floor4_step 6 0 0 4 92 0 0 0 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_3) (fun _ => v5_1_0_4) (by decide)
theorem v6_0_1_3 : Floor4 α 6 0 1 3 89 :=
  floor4_step 6 0 1 3 89 0 0 52 52 64 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_3) (fun _ => v6_0_1_2) (fun _ => v5_1_1_3) (by decide)
theorem v6_0_2_2 : Floor4 α 6 0 2 2 92 :=
  floor4_step 6 0 2 2 92 0 0 52 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_2) (fun _ => v6_0_2_1) (fun _ => v5_1_2_2) (by decide)
theorem v6_0_3_1 : Floor4 α 6 0 3 1 89 :=
  floor4_step 6 0 3 1 89 0 0 52 52 64 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_1) (fun _ => v6_0_3_0) (fun _ => v5_1_3_1) (by decide)
theorem v6_0_4_0 : Floor4 α 6 0 4 0 92 :=
  floor4_step 6 0 4 0 92 0 0 52 0 67 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_3_0) (fun _ => floor_zero _) (fun _ => v5_1_4_0) (by decide)
theorem v6_1_0_3 : Floor4 α 6 1 0 3 92 :=
  floor4_step 6 1 0 3 92 0 52 0 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_0_3) (fun _ => floor_zero _) (fun _ => v6_1_0_2) (fun _ => v5_2_0_3) (by decide)
theorem v6_1_1_2 : Floor4 α 6 1 1 2 92 :=
  floor4_step 6 1 1 2 92 0 52 52 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_1_2) (fun _ => v6_1_0_2) (fun _ => v6_1_1_1) (fun _ => v5_2_1_2) (by decide)
theorem v6_1_2_1 : Floor4 α 6 1 2 1 92 :=
  floor4_step 6 1 2 1 92 0 52 52 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_2_1) (fun _ => v6_1_1_1) (fun _ => v6_1_2_0) (fun _ => v5_2_2_1) (by decide)
theorem v6_1_3_0 : Floor4 α 6 1 3 0 92 :=
  floor4_step 6 1 3 0 92 0 52 52 0 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_3_0) (fun _ => v6_1_2_0) (fun _ => floor_zero _) (fun _ => v5_2_3_0) (by decide)
theorem v6_2_0_2 : Floor4 α 6 2 0 2 92 :=
  floor4_step 6 2 0 2 92 0 52 0 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_0_2) (fun _ => floor_zero _) (fun _ => v6_2_0_1) (fun _ => v5_3_0_2) (by decide)
theorem v6_2_1_1 : Floor4 α 6 2 1 1 92 :=
  floor4_step 6 2 1 1 92 0 52 52 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_1_1) (fun _ => v6_2_0_1) (fun _ => v6_2_1_0) (fun _ => v5_3_1_1) (by decide)
theorem v6_2_2_0 : Floor4 α 6 2 2 0 92 :=
  floor4_step 6 2 2 0 92 0 52 52 0 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_2_0) (fun _ => v6_2_1_0) (fun _ => floor_zero _) (fun _ => v5_3_2_0) (by decide)
theorem v6_3_0_1 : Floor4 α 6 3 0 1 92 :=
  floor4_step 6 3 0 1 92 0 52 0 52 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_0_1) (fun _ => floor_zero _) (fun _ => v6_3_0_0) (fun _ => v5_4_0_1) (by decide)
theorem v6_3_1_0 : Floor4 α 6 3 1 0 92 :=
  floor4_step 6 3 1 0 92 0 52 52 0 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_1_0) (fun _ => v6_3_0_0) (fun _ => floor_zero _) (fun _ => v5_4_1_0) (by decide)
theorem v6_4_0_0 : Floor4 α 6 4 0 0 92 :=
  floor4_step 6 4 0 0 92 0 52 0 0 67 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_5_0_0) (by decide)
theorem v7_0_0_2 : Floor4 α 7 0 0 2 75 :=
  floor4_step 7 0 0 2 75 0 0 0 48 52 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_1) (fun _ => v6_1_0_2) (by decide)
theorem v7_0_1_1 : Floor4 α 7 0 1 1 75 :=
  floor4_step 7 0 1 1 75 0 0 48 48 52 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_1) (fun _ => v7_0_1_0) (fun _ => v6_1_1_1) (by decide)
theorem v7_0_2_0 : Floor4 α 7 0 2 0 75 :=
  floor4_step 7 0 2 0 75 0 0 48 0 52 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_1_0) (fun _ => floor_zero _) (fun _ => v6_1_2_0) (by decide)
theorem v7_1_0_1 : Floor4 α 7 1 0 1 75 :=
  floor4_step 7 1 0 1 75 0 48 0 48 52 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_0_1) (fun _ => floor_zero _) (fun _ => v7_1_0_0) (fun _ => v6_2_0_1) (by decide)
theorem v7_1_1_0 : Floor4 α 7 1 1 0 75 :=
  floor4_step 7 1 1 0 75 0 48 48 0 52 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_1_0) (fun _ => v7_1_0_0) (fun _ => floor_zero _) (fun _ => v6_2_1_0) (by decide)
theorem v7_2_0_0 : Floor4 α 7 2 0 0 75 :=
  floor4_step 7 2 0 0 75 0 48 0 0 52 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_3_0_0) (by decide)
theorem v8_0_0_0 : Floor4 α 8 0 0 0 86 :=
  floor4_step 8 0 0 0 86 32 0 0 0 0 (by decide)
    (fun _ => v7_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
