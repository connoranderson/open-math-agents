import SevenMixedTable25M14
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_15 : Floor4 α 0 0 0 15 174 :=
  floor4_step 0 0 0 15 174 0 0 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_14 : Floor4 α 0 0 1 14 116 :=
  floor4_step 0 0 1 14 116 0 0 116 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_14) (fun _ => v0_0_1_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_13 : Floor4 α 0 0 2 13 93 :=
  floor4_step 0 0 2 13 93 0 0 74 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_13) (fun _ => v0_0_2_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_12 : Floor4 α 0 0 3 12 83 :=
  floor4_step 0 0 3 12 83 0 0 60 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_12) (fun _ => v0_0_3_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_11 : Floor4 α 0 0 4 11 78 :=
  floor4_step 0 0 4 11 78 0 0 54 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_11) (fun _ => v0_0_4_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_10 : Floor4 α 0 0 5 10 75 :=
  floor4_step 0 0 5 10 75 0 0 51 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_10) (fun _ => v0_0_5_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_9 : Floor4 α 0 0 6 9 74 :=
  floor4_step 0 0 6 9 74 0 0 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_9) (fun _ => v0_0_6_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_8 : Floor4 α 0 0 7 8 74 :=
  floor4_step 0 0 7 8 74 0 0 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_8) (fun _ => v0_0_7_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_7 : Floor4 α 0 0 8 7 74 :=
  floor4_step 0 0 8 7 74 0 0 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_7) (fun _ => v0_0_8_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_6 : Floor4 α 0 0 9 6 74 :=
  floor4_step 0 0 9 6 74 0 0 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_6) (fun _ => v0_0_9_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_5 : Floor4 α 0 0 10 5 75 :=
  floor4_step 0 0 10 5 75 0 0 49 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_5) (fun _ => v0_0_10_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_4 : Floor4 α 0 0 11 4 78 :=
  floor4_step 0 0 11 4 78 0 0 51 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_4) (fun _ => v0_0_11_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_3 : Floor4 α 0 0 12 3 83 :=
  floor4_step 0 0 12 3 83 0 0 54 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_3) (fun _ => v0_0_12_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_2 : Floor4 α 0 0 13 2 93 :=
  floor4_step 0 0 13 2 93 0 0 60 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_2) (fun _ => v0_0_13_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_1 : Floor4 α 0 0 14 1 116 :=
  floor4_step 0 0 14 1 116 0 0 74 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_1) (fun _ => v0_0_14_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_0 : Floor4 α 0 0 15 0 174 :=
  floor4_step 0 0 15 0 174 0 0 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_14 : Floor4 α 0 1 0 14 174 :=
  floor4_step 0 1 0 14 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_14) (fun _ => floor_zero _) (fun _ => v0_1_0_13) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_13 : Floor4 α 0 1 1 13 116 :=
  floor4_step 0 1 1 13 116 0 74 116 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_13) (fun _ => v0_1_0_13) (fun _ => v0_1_1_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_12 : Floor4 α 0 1 2 12 93 :=
  floor4_step 0 1 2 12 93 0 60 74 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_12) (fun _ => v0_1_1_12) (fun _ => v0_1_2_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_11 : Floor4 α 0 1 3 11 83 :=
  floor4_step 0 1 3 11 83 0 54 60 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_11) (fun _ => v0_1_2_11) (fun _ => v0_1_3_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_10 : Floor4 α 0 1 4 10 78 :=
  floor4_step 0 1 4 10 78 0 51 54 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_10) (fun _ => v0_1_3_10) (fun _ => v0_1_4_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_9 : Floor4 α 0 1 5 9 75 :=
  floor4_step 0 1 5 9 75 0 49 51 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_9) (fun _ => v0_1_4_9) (fun _ => v0_1_5_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_8 : Floor4 α 0 1 6 8 74 :=
  floor4_step 0 1 6 8 74 0 49 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_8) (fun _ => v0_1_5_8) (fun _ => v0_1_6_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_7 : Floor4 α 0 1 7 7 74 :=
  floor4_step 0 1 7 7 74 0 49 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_7) (fun _ => v0_1_6_7) (fun _ => v0_1_7_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_6 : Floor4 α 0 1 8 6 74 :=
  floor4_step 0 1 8 6 74 0 49 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_6) (fun _ => v0_1_7_6) (fun _ => v0_1_8_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_5 : Floor4 α 0 1 9 5 75 :=
  floor4_step 0 1 9 5 75 0 49 49 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_5) (fun _ => v0_1_8_5) (fun _ => v0_1_9_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_4 : Floor4 α 0 1 10 4 78 :=
  floor4_step 0 1 10 4 78 0 51 51 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_4) (fun _ => v0_1_9_4) (fun _ => v0_1_10_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_3 : Floor4 α 0 1 11 3 83 :=
  floor4_step 0 1 11 3 83 0 54 54 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_3) (fun _ => v0_1_10_3) (fun _ => v0_1_11_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_2 : Floor4 α 0 1 12 2 93 :=
  floor4_step 0 1 12 2 93 0 60 60 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_2) (fun _ => v0_1_11_2) (fun _ => v0_1_12_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_1 : Floor4 α 0 1 13 1 116 :=
  floor4_step 0 1 13 1 116 0 74 74 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_1) (fun _ => v0_1_12_1) (fun _ => v0_1_13_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_14_0 : Floor4 α 0 1 14 0 174 :=
  floor4_step 0 1 14 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_14_0) (fun _ => v0_1_13_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_13 : Floor4 α 0 2 0 13 174 :=
  floor4_step 0 2 0 13 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_13) (fun _ => floor_zero _) (fun _ => v0_2_0_12) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_12 : Floor4 α 0 2 1 12 116 :=
  floor4_step 0 2 1 12 116 0 74 116 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_12) (fun _ => v0_2_0_12) (fun _ => v0_2_1_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_11 : Floor4 α 0 2 2 11 93 :=
  floor4_step 0 2 2 11 93 0 60 74 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_11) (fun _ => v0_2_1_11) (fun _ => v0_2_2_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_10 : Floor4 α 0 2 3 10 83 :=
  floor4_step 0 2 3 10 83 0 54 60 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_10) (fun _ => v0_2_2_10) (fun _ => v0_2_3_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_9 : Floor4 α 0 2 4 9 78 :=
  floor4_step 0 2 4 9 78 0 51 54 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_9) (fun _ => v0_2_3_9) (fun _ => v0_2_4_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_8 : Floor4 α 0 2 5 8 75 :=
  floor4_step 0 2 5 8 75 0 49 51 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_8) (fun _ => v0_2_4_8) (fun _ => v0_2_5_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_7 : Floor4 α 0 2 6 7 74 :=
  floor4_step 0 2 6 7 74 0 49 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_7) (fun _ => v0_2_5_7) (fun _ => v0_2_6_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_6 : Floor4 α 0 2 7 6 74 :=
  floor4_step 0 2 7 6 74 0 49 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_6) (fun _ => v0_2_6_6) (fun _ => v0_2_7_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_5 : Floor4 α 0 2 8 5 75 :=
  floor4_step 0 2 8 5 75 0 49 49 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_5) (fun _ => v0_2_7_5) (fun _ => v0_2_8_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_4 : Floor4 α 0 2 9 4 78 :=
  floor4_step 0 2 9 4 78 0 51 51 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_4) (fun _ => v0_2_8_4) (fun _ => v0_2_9_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_3 : Floor4 α 0 2 10 3 83 :=
  floor4_step 0 2 10 3 83 0 54 54 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_3) (fun _ => v0_2_9_3) (fun _ => v0_2_10_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_2 : Floor4 α 0 2 11 2 93 :=
  floor4_step 0 2 11 2 93 0 60 60 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_2) (fun _ => v0_2_10_2) (fun _ => v0_2_11_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_1 : Floor4 α 0 2 12 1 116 :=
  floor4_step 0 2 12 1 116 0 74 74 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_1) (fun _ => v0_2_11_1) (fun _ => v0_2_12_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_13_0 : Floor4 α 0 2 13 0 174 :=
  floor4_step 0 2 13 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_13_0) (fun _ => v0_2_12_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_12 : Floor4 α 0 3 0 12 174 :=
  floor4_step 0 3 0 12 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_12) (fun _ => floor_zero _) (fun _ => v0_3_0_11) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_11 : Floor4 α 0 3 1 11 116 :=
  floor4_step 0 3 1 11 116 0 74 116 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_11) (fun _ => v0_3_0_11) (fun _ => v0_3_1_10) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_10 : Floor4 α 0 3 2 10 93 :=
  floor4_step 0 3 2 10 93 0 60 74 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_10) (fun _ => v0_3_1_10) (fun _ => v0_3_2_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_9 : Floor4 α 0 3 3 9 83 :=
  floor4_step 0 3 3 9 83 0 54 60 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_9) (fun _ => v0_3_2_9) (fun _ => v0_3_3_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_8 : Floor4 α 0 3 4 8 78 :=
  floor4_step 0 3 4 8 78 0 51 54 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_8) (fun _ => v0_3_3_8) (fun _ => v0_3_4_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_7 : Floor4 α 0 3 5 7 75 :=
  floor4_step 0 3 5 7 75 0 49 51 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_7) (fun _ => v0_3_4_7) (fun _ => v0_3_5_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_6 : Floor4 α 0 3 6 6 74 :=
  floor4_step 0 3 6 6 74 0 49 49 49 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_6) (fun _ => v0_3_5_6) (fun _ => v0_3_6_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_5 : Floor4 α 0 3 7 5 75 :=
  floor4_step 0 3 7 5 75 0 49 49 51 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_5) (fun _ => v0_3_6_5) (fun _ => v0_3_7_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_4 : Floor4 α 0 3 8 4 78 :=
  floor4_step 0 3 8 4 78 0 51 51 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_4) (fun _ => v0_3_7_4) (fun _ => v0_3_8_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_3 : Floor4 α 0 3 9 3 83 :=
  floor4_step 0 3 9 3 83 0 54 54 60 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_3) (fun _ => v0_3_8_3) (fun _ => v0_3_9_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_2 : Floor4 α 0 3 10 2 93 :=
  floor4_step 0 3 10 2 93 0 60 60 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_2) (fun _ => v0_3_9_2) (fun _ => v0_3_10_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_11_1 : Floor4 α 0 3 11 1 116 :=
  floor4_step 0 3 11 1 116 0 74 74 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_11_1) (fun _ => v0_3_10_1) (fun _ => v0_3_11_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_12_0 : Floor4 α 0 3 12 0 174 :=
  floor4_step 0 3 12 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_12_0) (fun _ => v0_3_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_11 : Floor4 α 0 4 0 11 174 :=
  floor4_step 0 4 0 11 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_11) (fun _ => floor_zero _) (fun _ => v0_4_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_10 : Floor4 α 0 4 1 10 117 :=
  floor4_step 0 4 1 10 117 0 74 116 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_10) (fun _ => v0_4_0_10) (fun _ => v0_4_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_9 : Floor4 α 0 4 2 9 95 :=
  floor4_step 0 4 2 9 95 0 60 75 62 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_9) (fun _ => v0_4_1_9) (fun _ => v0_4_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_8 : Floor4 α 0 4 3 8 86 :=
  floor4_step 0 4 3 8 86 0 54 62 57 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_8) (fun _ => v0_4_2_8) (fun _ => v0_4_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_7 : Floor4 α 0 4 4 7 82 :=
  floor4_step 0 4 4 7 82 0 51 57 55 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_7) (fun _ => v0_4_3_7) (fun _ => v0_4_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_6 : Floor4 α 0 4 5 6 80 :=
  floor4_step 0 4 5 6 80 0 49 55 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_6) (fun _ => v0_4_4_6) (fun _ => v0_4_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_5 : Floor4 α 0 4 6 5 80 :=
  floor4_step 0 4 6 5 80 0 49 54 55 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_5) (fun _ => v0_4_5_5) (fun _ => v0_4_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_4 : Floor4 α 0 4 7 4 82 :=
  floor4_step 0 4 7 4 82 0 51 55 57 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_4) (fun _ => v0_4_6_4) (fun _ => v0_4_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_3 : Floor4 α 0 4 8 3 86 :=
  floor4_step 0 4 8 3 86 0 54 57 62 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_3) (fun _ => v0_4_7_3) (fun _ => v0_4_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_2 : Floor4 α 0 4 9 2 95 :=
  floor4_step 0 4 9 2 95 0 60 62 75 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_2) (fun _ => v0_4_8_2) (fun _ => v0_4_9_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_10_1 : Floor4 α 0 4 10 1 117 :=
  floor4_step 0 4 10 1 117 0 74 75 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_10_1) (fun _ => v0_4_9_1) (fun _ => v0_4_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_11_0 : Floor4 α 0 4 11 0 174 :=
  floor4_step 0 4 11 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_11_0) (fun _ => v0_4_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_10 : Floor4 α 0 5 0 10 174 :=
  floor4_step 0 5 0 10 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_10) (fun _ => floor_zero _) (fun _ => v0_5_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_9 : Floor4 α 0 5 1 9 121 :=
  floor4_step 0 5 1 9 121 0 75 116 79 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_9) (fun _ => v0_5_0_9) (fun _ => v0_5_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_8 : Floor4 α 0 5 2 8 102 :=
  floor4_step 0 5 2 8 102 0 62 79 68 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_8) (fun _ => v0_5_1_8) (fun _ => v0_5_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_7 : Floor4 α 0 5 3 7 95 :=
  floor4_step 0 5 3 7 95 0 57 68 65 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_7) (fun _ => v0_5_2_7) (fun _ => v0_5_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_6 : Floor4 α 0 5 4 6 93 :=
  floor4_step 0 5 4 6 93 0 55 65 65 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_6) (fun _ => v0_5_3_6) (fun _ => v0_5_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_5 : Floor4 α 0 5 5 5 92 :=
  floor4_step 0 5 5 5 92 0 54 65 65 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_5) (fun _ => v0_5_4_5) (fun _ => v0_5_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_4 : Floor4 α 0 5 6 4 93 :=
  floor4_step 0 5 6 4 93 0 55 65 65 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_4) (fun _ => v0_5_5_4) (fun _ => v0_5_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_3 : Floor4 α 0 5 7 3 95 :=
  floor4_step 0 5 7 3 95 0 57 65 68 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_3) (fun _ => v0_5_6_3) (fun _ => v0_5_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_2 : Floor4 α 0 5 8 2 102 :=
  floor4_step 0 5 8 2 102 0 62 68 79 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_2) (fun _ => v0_5_7_2) (fun _ => v0_5_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_1 : Floor4 α 0 5 9 1 121 :=
  floor4_step 0 5 9 1 121 0 75 79 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_1) (fun _ => v0_5_8_1) (fun _ => v0_5_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_10_0 : Floor4 α 0 5 10 0 174 :=
  floor4_step 0 5 10 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_10_0) (fun _ => v0_5_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_9 : Floor4 α 0 6 0 9 174 :=
  floor4_step 0 6 0 9 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_9) (fun _ => floor_zero _) (fun _ => v0_6_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_8 : Floor4 α 0 6 1 8 128 :=
  floor4_step 0 6 1 8 128 0 79 116 86 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_8) (fun _ => v0_6_0_8) (fun _ => v0_6_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_7 : Floor4 α 0 6 2 7 114 :=
  floor4_step 0 6 2 7 114 0 68 86 79 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_7) (fun _ => v0_6_1_7) (fun _ => v0_6_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_6 : Floor4 α 0 6 3 6 111 :=
  floor4_step 0 6 3 6 111 0 65 79 79 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_6) (fun _ => v0_6_2_6) (fun _ => v0_6_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_5 : Floor4 α 0 6 4 5 111 :=
  floor4_step 0 6 4 5 111 0 65 79 80 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_5) (fun _ => v0_6_3_5) (fun _ => v0_6_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_4 : Floor4 α 0 6 5 4 111 :=
  floor4_step 0 6 5 4 111 0 65 80 79 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_4) (fun _ => v0_6_4_4) (fun _ => v0_6_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_3 : Floor4 α 0 6 6 3 111 :=
  floor4_step 0 6 6 3 111 0 65 79 79 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_3) (fun _ => v0_6_5_3) (fun _ => v0_6_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_2 : Floor4 α 0 6 7 2 114 :=
  floor4_step 0 6 7 2 114 0 68 79 86 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_2) (fun _ => v0_6_6_2) (fun _ => v0_6_7_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_8_1 : Floor4 α 0 6 8 1 128 :=
  floor4_step 0 6 8 1 128 0 79 86 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_8_1) (fun _ => v0_6_7_1) (fun _ => v0_6_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_9_0 : Floor4 α 0 6 9 0 174 :=
  floor4_step 0 6 9 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_9_0) (fun _ => v0_6_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_8 : Floor4 α 0 7 0 8 174 :=
  floor4_step 0 7 0 8 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_8) (fun _ => floor_zero _) (fun _ => v0_7_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_7 : Floor4 α 0 7 1 7 138 :=
  floor4_step 0 7 1 7 138 0 86 116 94 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_7) (fun _ => v0_7_0_7) (fun _ => v0_7_1_6) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_6 : Floor4 α 0 7 2 6 130 :=
  floor4_step 0 7 2 6 130 0 79 94 92 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_6) (fun _ => v0_7_1_6) (fun _ => v0_7_2_5) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_5 : Floor4 α 0 7 3 5 131 :=
  floor4_step 0 7 3 5 131 0 79 92 95 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_5) (fun _ => v0_7_2_5) (fun _ => v0_7_3_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_4 : Floor4 α 0 7 4 4 132 :=
  floor4_step 0 7 4 4 132 0 80 95 95 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_4) (fun _ => v0_7_3_4) (fun _ => v0_7_4_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_3 : Floor4 α 0 7 5 3 131 :=
  floor4_step 0 7 5 3 131 0 79 95 92 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_3) (fun _ => v0_7_4_3) (fun _ => v0_7_5_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_6_2 : Floor4 α 0 7 6 2 130 :=
  floor4_step 0 7 6 2 130 0 79 92 94 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_6_2) (fun _ => v0_7_5_2) (fun _ => v0_7_6_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_7_1 : Floor4 α 0 7 7 1 138 :=
  floor4_step 0 7 7 1 138 0 86 94 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_7_1) (fun _ => v0_7_6_1) (fun _ => v0_7_7_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_8_0 : Floor4 α 0 7 8 0 174 :=
  floor4_step 0 7 8 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_8_0) (fun _ => v0_7_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_7 : Floor4 α 0 8 0 7 174 :=
  floor4_step 0 8 0 7 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_7) (fun _ => floor_zero _) (fun _ => v0_8_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_6 : Floor4 α 0 8 1 6 148 :=
  floor4_step 0 8 1 6 148 0 94 116 102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_6) (fun _ => v0_8_0_6) (fun _ => v0_8_1_5) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_5 : Floor4 α 0 8 2 5 146 :=
  floor4_step 0 8 2 5 146 0 92 102 104 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_5) (fun _ => v0_8_1_5) (fun _ => v0_8_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_4 : Floor4 α 0 8 3 4 150 :=
  floor4_step 0 8 3 4 150 0 95 104 106 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_4) (fun _ => v0_8_2_4) (fun _ => v0_8_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_3 : Floor4 α 0 8 4 3 150 :=
  floor4_step 0 8 4 3 150 0 95 106 104 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_3) (fun _ => v0_8_3_3) (fun _ => v0_8_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_5_2 : Floor4 α 0 8 5 2 146 :=
  floor4_step 0 8 5 2 146 0 92 104 102 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_5_2) (fun _ => v0_8_4_2) (fun _ => v0_8_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_6_1 : Floor4 α 0 8 6 1 148 :=
  floor4_step 0 8 6 1 148 0 94 102 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_6_1) (fun _ => v0_8_5_1) (fun _ => v0_8_6_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_7_0 : Floor4 α 0 8 7 0 174 :=
  floor4_step 0 8 7 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_7_0) (fun _ => v0_8_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_6 : Floor4 α 0 9 0 6 174 :=
  floor4_step 0 9 0 6 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_6) (fun _ => floor_zero _) (fun _ => v0_9_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_5 : Floor4 α 0 9 1 5 158 :=
  floor4_step 0 9 1 5 158 0 102 116 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_5) (fun _ => v0_9_0_5) (fun _ => v0_9_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_9_2_4 : Floor4 α 0 9 2 4 161 :=
  floor4_step 0 9 2 4 161 0 104 109 112 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_2_4) (fun _ => v0_9_1_4) (fun _ => v0_9_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_9_3_3 : Floor4 α 0 9 3 3 163 :=
  floor4_step 0 9 3 3 163 0 106 112 112 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_3_3) (fun _ => v0_9_2_3) (fun _ => v0_9_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_9_4_2 : Floor4 α 0 9 4 2 161 :=
  floor4_step 0 9 4 2 161 0 104 112 109 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_4_2) (fun _ => v0_9_3_2) (fun _ => v0_9_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_9_5_1 : Floor4 α 0 9 5 1 158 :=
  floor4_step 0 9 5 1 158 0 102 109 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_5_1) (fun _ => v0_9_4_1) (fun _ => v0_9_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_6_0 : Floor4 α 0 9 6 0 174 :=
  floor4_step 0 9 6 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_6_0) (fun _ => v0_9_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_10_0_5 : Floor4 α 0 10 0 5 174 :=
  floor4_step 0 10 0 5 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_5) (fun _ => floor_zero _) (fun _ => v0_10_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_10_1_4 : Floor4 α 0 10 1 4 166 :=
  floor4_step 0 10 1 4 166 0 109 116 113 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_1_4) (fun _ => v0_10_0_4) (fun _ => v0_10_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_10_2_3 : Floor4 α 0 10 2 3 170 :=
  floor4_step 0 10 2 3 170 0 112 113 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_2_3) (fun _ => v0_10_1_3) (fun _ => v0_10_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_10_3_2 : Floor4 α 0 10 3 2 170 :=
  floor4_step 0 10 3 2 170 0 112 116 113 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_3_2) (fun _ => v0_10_2_2) (fun _ => v0_10_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_10_4_1 : Floor4 α 0 10 4 1 166 :=
  floor4_step 0 10 4 1 166 0 109 113 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_4_1) (fun _ => v0_10_3_1) (fun _ => v0_10_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_10_5_0 : Floor4 α 0 10 5 0 174 :=
  floor4_step 0 10 5 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_5_0) (fun _ => v0_10_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_13 : Floor4 α 1 0 0 13 151 :=
  floor4_step 1 0 0 13 151 0 0 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_12) (fun _ => v0_1_0_13) (by decide)
theorem v1_0_1_12 : Floor4 α 1 0 1 12 98 :=
  floor4_step 1 0 1 12 98 45 0 98 61 0 (by decide)
    (fun _ => v0_0_1_12) (fun _ => floor_zero _) (fun _ => v1_0_0_12) (fun _ => v1_0_1_11) (fun _ => floor_zero _) (by decide)
theorem v1_0_2_11 : Floor4 α 1 0 2 11 77 :=
  floor4_step 1 0 2 11 77 37 0 61 48 0 (by decide)
    (fun _ => v0_0_2_11) (fun _ => floor_zero _) (fun _ => v1_0_1_11) (fun _ => v1_0_2_10) (fun _ => floor_zero _) (by decide)
theorem v1_0_3_10 : Floor4 α 1 0 3 10 68 :=
  floor4_step 1 0 3 10 68 0 0 48 42 54 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_10) (fun _ => v1_0_3_9) (fun _ => v0_1_3_10) (by decide)
theorem v1_0_4_9 : Floor4 α 1 0 4 9 63 :=
  floor4_step 1 0 4 9 63 32 0 42 40 0 (by decide)
    (fun _ => v0_0_4_9) (fun _ => floor_zero _) (fun _ => v1_0_3_9) (fun _ => v1_0_4_8) (fun _ => floor_zero _) (by decide)
theorem v1_0_5_8 : Floor4 α 1 0 5 8 61 :=
  floor4_step 1 0 5 8 61 31 0 40 39 0 (by decide)
    (fun _ => v0_0_5_8) (fun _ => floor_zero _) (fun _ => v1_0_4_8) (fun _ => v1_0_5_7) (fun _ => floor_zero _) (by decide)
theorem v1_0_6_7 : Floor4 α 1 0 6 7 61 :=
  floor4_step 1 0 6 7 61 0 0 39 39 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_7) (fun _ => v1_0_6_6) (fun _ => v0_1_6_7) (by decide)
theorem v1_0_7_6 : Floor4 α 1 0 7 6 61 :=
  floor4_step 1 0 7 6 61 0 0 39 39 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_6) (fun _ => v1_0_7_5) (fun _ => v0_1_7_6) (by decide)
theorem v1_0_8_5 : Floor4 α 1 0 8 5 61 :=
  floor4_step 1 0 8 5 61 31 0 39 40 0 (by decide)
    (fun _ => v0_0_8_5) (fun _ => floor_zero _) (fun _ => v1_0_7_5) (fun _ => v1_0_8_4) (fun _ => floor_zero _) (by decide)
theorem v1_0_9_4 : Floor4 α 1 0 9 4 63 :=
  floor4_step 1 0 9 4 63 32 0 40 42 0 (by decide)
    (fun _ => v0_0_9_4) (fun _ => floor_zero _) (fun _ => v1_0_8_4) (fun _ => v1_0_9_3) (fun _ => floor_zero _) (by decide)
theorem v1_0_10_3 : Floor4 α 1 0 10 3 68 :=
  floor4_step 1 0 10 3 68 0 0 42 48 54 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_3) (fun _ => v1_0_10_2) (fun _ => v0_1_10_3) (by decide)
theorem v1_0_11_2 : Floor4 α 1 0 11 2 77 :=
  floor4_step 1 0 11 2 77 37 0 48 61 0 (by decide)
    (fun _ => v0_0_11_2) (fun _ => floor_zero _) (fun _ => v1_0_10_2) (fun _ => v1_0_11_1) (fun _ => floor_zero _) (by decide)
theorem v1_0_12_1 : Floor4 α 1 0 12 1 98 :=
  floor4_step 1 0 12 1 98 45 0 61 98 0 (by decide)
    (fun _ => v0_0_12_1) (fun _ => floor_zero _) (fun _ => v1_0_11_1) (fun _ => v1_0_12_0) (fun _ => floor_zero _) (by decide)
theorem v1_0_13_0 : Floor4 α 1 0 13 0 151 :=
  floor4_step 1 0 13 0 151 0 0 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_0) (fun _ => floor_zero _) (fun _ => v0_1_13_0) (by decide)
theorem v1_1_0_12 : Floor4 α 1 1 0 12 151 :=
  floor4_step 1 1 0 12 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_0_12) (fun _ => floor_zero _) (fun _ => v1_1_0_11) (fun _ => v0_2_0_12) (by decide)
theorem v1_1_1_11 : Floor4 α 1 1 1 11 98 :=
  floor4_step 1 1 1 11 98 45 61 98 61 0 (by decide)
    (fun _ => v0_1_1_11) (fun _ => v1_0_1_11) (fun _ => v1_1_0_11) (fun _ => v1_1_1_10) (fun _ => floor_zero _) (by decide)
theorem v1_1_2_10 : Floor4 α 1 1 2 10 77 :=
  floor4_step 1 1 2 10 77 37 48 61 48 0 (by decide)
    (fun _ => v0_1_2_10) (fun _ => v1_0_2_10) (fun _ => v1_1_1_10) (fun _ => v1_1_2_9) (fun _ => floor_zero _) (by decide)
theorem v1_1_3_9 : Floor4 α 1 1 3 9 68 :=
  floor4_step 1 1 3 9 68 0 42 48 42 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_9) (fun _ => v1_1_2_9) (fun _ => v1_1_3_8) (fun _ => v0_2_3_9) (by decide)
theorem v1_1_4_8 : Floor4 α 1 1 4 8 63 :=
  floor4_step 1 1 4 8 63 32 40 42 40 0 (by decide)
    (fun _ => v0_1_4_8) (fun _ => v1_0_4_8) (fun _ => v1_1_3_8) (fun _ => v1_1_4_7) (fun _ => floor_zero _) (by decide)
theorem v1_1_5_7 : Floor4 α 1 1 5 7 61 :=
  floor4_step 1 1 5 7 61 31 39 40 39 0 (by decide)
    (fun _ => v0_1_5_7) (fun _ => v1_0_5_7) (fun _ => v1_1_4_7) (fun _ => v1_1_5_6) (fun _ => floor_zero _) (by decide)
theorem v1_1_6_6 : Floor4 α 1 1 6 6 61 :=
  floor4_step 1 1 6 6 61 0 39 39 39 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_6) (fun _ => v1_1_5_6) (fun _ => v1_1_6_5) (fun _ => v0_2_6_6) (by decide)
theorem v1_1_7_5 : Floor4 α 1 1 7 5 61 :=
  floor4_step 1 1 7 5 61 31 39 39 40 0 (by decide)
    (fun _ => v0_1_7_5) (fun _ => v1_0_7_5) (fun _ => v1_1_6_5) (fun _ => v1_1_7_4) (fun _ => floor_zero _) (by decide)
theorem v1_1_8_4 : Floor4 α 1 1 8 4 63 :=
  floor4_step 1 1 8 4 63 32 40 40 42 0 (by decide)
    (fun _ => v0_1_8_4) (fun _ => v1_0_8_4) (fun _ => v1_1_7_4) (fun _ => v1_1_8_3) (fun _ => floor_zero _) (by decide)
theorem v1_1_9_3 : Floor4 α 1 1 9 3 68 :=
  floor4_step 1 1 9 3 68 0 42 42 48 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_3) (fun _ => v1_1_8_3) (fun _ => v1_1_9_2) (fun _ => v0_2_9_3) (by decide)
theorem v1_1_10_2 : Floor4 α 1 1 10 2 77 :=
  floor4_step 1 1 10 2 77 37 48 48 61 0 (by decide)
    (fun _ => v0_1_10_2) (fun _ => v1_0_10_2) (fun _ => v1_1_9_2) (fun _ => v1_1_10_1) (fun _ => floor_zero _) (by decide)
theorem v1_1_11_1 : Floor4 α 1 1 11 1 98 :=
  floor4_step 1 1 11 1 98 45 61 61 98 0 (by decide)
    (fun _ => v0_1_11_1) (fun _ => v1_0_11_1) (fun _ => v1_1_10_1) (fun _ => v1_1_11_0) (fun _ => floor_zero _) (by decide)
theorem v1_1_12_0 : Floor4 α 1 1 12 0 151 :=
  floor4_step 1 1 12 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_12_0) (fun _ => v1_1_11_0) (fun _ => floor_zero _) (fun _ => v0_2_12_0) (by decide)
theorem v1_2_0_11 : Floor4 α 1 2 0 11 151 :=
  floor4_step 1 2 0 11 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_0_11) (fun _ => floor_zero _) (fun _ => v1_2_0_10) (fun _ => v0_3_0_11) (by decide)
theorem v1_2_1_10 : Floor4 α 1 2 1 10 98 :=
  floor4_step 1 2 1 10 98 45 61 98 61 0 (by decide)
    (fun _ => v0_2_1_10) (fun _ => v1_1_1_10) (fun _ => v1_2_0_10) (fun _ => v1_2_1_9) (fun _ => floor_zero _) (by decide)
theorem v1_2_2_9 : Floor4 α 1 2 2 9 78 :=
  floor4_step 1 2 2 9 78 37 48 61 49 0 (by decide)
    (fun _ => v0_2_2_9) (fun _ => v1_1_2_9) (fun _ => v1_2_1_9) (fun _ => v1_2_2_8) (fun _ => floor_zero _) (by decide)
theorem v1_2_3_8 : Floor4 α 1 2 3 8 69 :=
  floor4_step 1 2 3 8 69 0 42 49 43 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_8) (fun _ => v1_2_2_8) (fun _ => v1_2_3_7) (fun _ => v0_3_3_8) (by decide)
theorem v1_2_4_7 : Floor4 α 1 2 4 7 65 :=
  floor4_step 1 2 4 7 65 32 40 43 42 0 (by decide)
    (fun _ => v0_2_4_7) (fun _ => v1_1_4_7) (fun _ => v1_2_3_7) (fun _ => v1_2_4_6) (fun _ => floor_zero _) (by decide)
theorem v1_2_5_6 : Floor4 α 1 2 5 6 64 :=
  floor4_step 1 2 5 6 64 31 39 42 42 0 (by decide)
    (fun _ => v0_2_5_6) (fun _ => v1_1_5_6) (fun _ => v1_2_4_6) (fun _ => v1_2_5_5) (fun _ => floor_zero _) (by decide)
theorem v1_2_6_5 : Floor4 α 1 2 6 5 64 :=
  floor4_step 1 2 6 5 64 31 39 42 42 0 (by decide)
    (fun _ => v0_2_6_5) (fun _ => v1_1_6_5) (fun _ => v1_2_5_5) (fun _ => v1_2_6_4) (fun _ => floor_zero _) (by decide)
theorem v1_2_7_4 : Floor4 α 1 2 7 4 65 :=
  floor4_step 1 2 7 4 65 32 40 42 43 0 (by decide)
    (fun _ => v0_2_7_4) (fun _ => v1_1_7_4) (fun _ => v1_2_6_4) (fun _ => v1_2_7_3) (fun _ => floor_zero _) (by decide)
theorem v1_2_8_3 : Floor4 α 1 2 8 3 69 :=
  floor4_step 1 2 8 3 69 0 42 43 49 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_8_3) (fun _ => v1_2_7_3) (fun _ => v1_2_8_2) (fun _ => v0_3_8_3) (by decide)
theorem v1_2_9_2 : Floor4 α 1 2 9 2 78 :=
  floor4_step 1 2 9 2 78 37 48 49 61 0 (by decide)
    (fun _ => v0_2_9_2) (fun _ => v1_1_9_2) (fun _ => v1_2_8_2) (fun _ => v1_2_9_1) (fun _ => floor_zero _) (by decide)
theorem v1_2_10_1 : Floor4 α 1 2 10 1 98 :=
  floor4_step 1 2 10 1 98 45 61 61 98 0 (by decide)
    (fun _ => v0_2_10_1) (fun _ => v1_1_10_1) (fun _ => v1_2_9_1) (fun _ => v1_2_10_0) (fun _ => floor_zero _) (by decide)
theorem v1_2_11_0 : Floor4 α 1 2 11 0 151 :=
  floor4_step 1 2 11 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_11_0) (fun _ => v1_2_10_0) (fun _ => floor_zero _) (fun _ => v0_3_11_0) (by decide)
theorem v1_3_0_10 : Floor4 α 1 3 0 10 151 :=
  floor4_step 1 3 0 10 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_0_10) (fun _ => floor_zero _) (fun _ => v1_3_0_9) (fun _ => v0_4_0_10) (by decide)
theorem v1_3_1_9 : Floor4 α 1 3 1 9 100 :=
  floor4_step 1 3 1 9 100 45 61 98 63 0 (by decide)
    (fun _ => v0_3_1_9) (fun _ => v1_2_1_9) (fun _ => v1_3_0_9) (fun _ => v1_3_1_8) (fun _ => floor_zero _) (by decide)
theorem v1_3_2_8 : Floor4 α 1 3 2 8 82 :=
  floor4_step 1 3 2 8 82 0 49 63 52 62 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_2_8) (fun _ => v1_3_1_8) (fun _ => v1_3_2_7) (fun _ => v0_4_2_8) (by decide)
theorem v1_3_3_7 : Floor4 α 1 3 3 7 75 :=
  floor4_step 1 3 3 7 75 0 43 52 49 57 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_7) (fun _ => v1_3_2_7) (fun _ => v1_3_3_6) (fun _ => v0_4_3_7) (by decide)
theorem v1_3_4_6 : Floor4 α 1 3 4 6 72 :=
  floor4_step 1 3 4 6 72 32 42 49 48 0 (by decide)
    (fun _ => v0_3_4_6) (fun _ => v1_2_4_6) (fun _ => v1_3_3_6) (fun _ => v1_3_4_5) (fun _ => floor_zero _) (by decide)
theorem v1_3_5_5 : Floor4 α 1 3 5 5 72 :=
  floor4_step 1 3 5 5 72 0 42 48 48 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_5) (fun _ => v1_3_4_5) (fun _ => v1_3_5_4) (fun _ => v0_4_5_5) (by decide)
theorem v1_3_6_4 : Floor4 α 1 3 6 4 72 :=
  floor4_step 1 3 6 4 72 32 42 48 49 0 (by decide)
    (fun _ => v0_3_6_4) (fun _ => v1_2_6_4) (fun _ => v1_3_5_4) (fun _ => v1_3_6_3) (fun _ => floor_zero _) (by decide)
theorem v1_3_7_3 : Floor4 α 1 3 7 3 75 :=
  floor4_step 1 3 7 3 75 0 43 49 52 57 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_7_3) (fun _ => v1_3_6_3) (fun _ => v1_3_7_2) (fun _ => v0_4_7_3) (by decide)
theorem v1_3_8_2 : Floor4 α 1 3 8 2 82 :=
  floor4_step 1 3 8 2 82 0 49 52 63 62 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_8_2) (fun _ => v1_3_7_2) (fun _ => v1_3_8_1) (fun _ => v0_4_8_2) (by decide)
theorem v1_3_9_1 : Floor4 α 1 3 9 1 100 :=
  floor4_step 1 3 9 1 100 45 61 63 98 0 (by decide)
    (fun _ => v0_3_9_1) (fun _ => v1_2_9_1) (fun _ => v1_3_8_1) (fun _ => v1_3_9_0) (fun _ => floor_zero _) (by decide)
theorem v1_3_10_0 : Floor4 α 1 3 10 0 151 :=
  floor4_step 1 3 10 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_10_0) (fun _ => v1_3_9_0) (fun _ => floor_zero _) (fun _ => v0_4_10_0) (by decide)
theorem v1_4_0_9 : Floor4 α 1 4 0 9 151 :=
  floor4_step 1 4 0 9 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_0_9) (fun _ => floor_zero _) (fun _ => v1_4_0_8) (fun _ => v0_5_0_9) (by decide)
theorem v1_4_1_8 : Floor4 α 1 4 1 8 106 :=
  floor4_step 1 4 1 8 106 0 63 98 68 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_8) (fun _ => v1_4_0_8) (fun _ => v1_4_1_7) (fun _ => v0_5_1_8) (by decide)
theorem v1_4_2_7 : Floor4 α 1 4 2 7 91 :=
  floor4_step 1 4 2 7 91 0 52 68 61 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_7) (fun _ => v1_4_1_7) (fun _ => v1_4_2_6) (fun _ => v0_5_2_7) (by decide)
theorem v1_4_3_6 : Floor4 α 1 4 3 6 87 :=
  floor4_step 1 4 3 6 87 37 49 61 60 0 (by decide)
    (fun _ => v0_4_3_6) (fun _ => v1_3_3_6) (fun _ => v1_4_2_6) (fun _ => v1_4_3_5) (fun _ => floor_zero _) (by decide)
theorem v1_4_4_5 : Floor4 α 1 4 4 5 87 :=
  floor4_step 1 4 4 5 87 0 48 60 61 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_5) (fun _ => v1_4_3_5) (fun _ => v1_4_4_4) (fun _ => v0_5_4_5) (by decide)
theorem v1_4_5_4 : Floor4 α 1 4 5 4 87 :=
  floor4_step 1 4 5 4 87 0 48 61 60 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_4) (fun _ => v1_4_4_4) (fun _ => v1_4_5_3) (fun _ => v0_5_5_4) (by decide)
theorem v1_4_6_3 : Floor4 α 1 4 6 3 87 :=
  floor4_step 1 4 6 3 87 37 49 60 61 0 (by decide)
    (fun _ => v0_4_6_3) (fun _ => v1_3_6_3) (fun _ => v1_4_5_3) (fun _ => v1_4_6_2) (fun _ => floor_zero _) (by decide)
theorem v1_4_7_2 : Floor4 α 1 4 7 2 91 :=
  floor4_step 1 4 7 2 91 0 52 61 68 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_7_2) (fun _ => v1_4_6_2) (fun _ => v1_4_7_1) (fun _ => v0_5_7_2) (by decide)
theorem v1_4_8_1 : Floor4 α 1 4 8 1 106 :=
  floor4_step 1 4 8 1 106 0 63 68 98 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_8_1) (fun _ => v1_4_7_1) (fun _ => v1_4_8_0) (fun _ => v0_5_8_1) (by decide)
theorem v1_4_9_0 : Floor4 α 1 4 9 0 151 :=
  floor4_step 1 4 9 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_9_0) (fun _ => v1_4_8_0) (fun _ => floor_zero _) (fun _ => v0_5_9_0) (by decide)
theorem v1_5_0_8 : Floor4 α 1 5 0 8 151 :=
  floor4_step 1 5 0 8 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_8) (fun _ => floor_zero _) (fun _ => v1_5_0_7) (fun _ => v0_6_0_8) (by decide)
theorem v1_5_1_7 : Floor4 α 1 5 1 7 114 :=
  floor4_step 1 5 1 7 114 0 68 98 75 86 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_7) (fun _ => v1_5_0_7) (fun _ => v1_5_1_6) (fun _ => v0_6_1_7) (by decide)
theorem v1_5_2_6 : Floor4 α 1 5 2 6 106 :=
  floor4_step 1 5 2 6 106 0 61 75 73 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_6) (fun _ => v1_5_1_6) (fun _ => v1_5_2_5) (fun _ => v0_6_2_6) (by decide)
theorem v1_5_3_5 : Floor4 α 1 5 3 5 106 :=
  floor4_step 1 5 3 5 106 0 60 73 75 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_5) (fun _ => v1_5_2_5) (fun _ => v1_5_3_4) (fun _ => v0_6_3_5) (by decide)
theorem v1_5_4_4 : Floor4 α 1 5 4 4 107 :=
  floor4_step 1 5 4 4 107 0 61 75 75 80 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_4) (fun _ => v1_5_3_4) (fun _ => v1_5_4_3) (fun _ => v0_6_4_4) (by decide)
theorem v1_5_5_3 : Floor4 α 1 5 5 3 106 :=
  floor4_step 1 5 5 3 106 0 60 75 73 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_3) (fun _ => v1_5_4_3) (fun _ => v1_5_5_2) (fun _ => v0_6_5_3) (by decide)
theorem v1_5_6_2 : Floor4 α 1 5 6 2 106 :=
  floor4_step 1 5 6 2 106 0 61 73 75 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_2) (fun _ => v1_5_5_2) (fun _ => v1_5_6_1) (fun _ => v0_6_6_2) (by decide)
theorem v1_5_7_1 : Floor4 α 1 5 7 1 114 :=
  floor4_step 1 5 7 1 114 0 68 75 98 86 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_7_1) (fun _ => v1_5_6_1) (fun _ => v1_5_7_0) (fun _ => v0_6_7_1) (by decide)
theorem v1_5_8_0 : Floor4 α 1 5 8 0 151 :=
  floor4_step 1 5 8 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_8_0) (fun _ => v1_5_7_0) (fun _ => floor_zero _) (fun _ => v0_6_8_0) (by decide)
theorem v1_6_0_7 : Floor4 α 1 6 0 7 151 :=
  floor4_step 1 6 0 7 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_7) (fun _ => floor_zero _) (fun _ => v1_6_0_6) (fun _ => v0_7_0_7) (by decide)
theorem v1_6_1_6 : Floor4 α 1 6 1 6 124 :=
  floor4_step 1 6 1 6 124 0 75 98 83 94 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_6) (fun _ => v1_6_0_6) (fun _ => v1_6_1_5) (fun _ => v0_7_1_6) (by decide)
theorem v1_6_2_5 : Floor4 α 1 6 2 5 122 :=
  floor4_step 1 6 2 5 122 0 73 83 86 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_5) (fun _ => v1_6_1_5) (fun _ => v1_6_2_4) (fun _ => v0_7_2_5) (by decide)
theorem v1_6_3_4 : Floor4 α 1 6 3 4 125 :=
  floor4_step 1 6 3 4 125 0 75 86 88 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_3_4) (fun _ => v1_6_2_4) (fun _ => v1_6_3_3) (fun _ => v0_7_3_4) (by decide)
theorem v1_6_4_3 : Floor4 α 1 6 4 3 125 :=
  floor4_step 1 6 4 3 125 0 75 88 86 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_4_3) (fun _ => v1_6_3_3) (fun _ => v1_6_4_2) (fun _ => v0_7_4_3) (by decide)
theorem v1_6_5_2 : Floor4 α 1 6 5 2 122 :=
  floor4_step 1 6 5 2 122 0 73 86 83 92 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_5_2) (fun _ => v1_6_4_2) (fun _ => v1_6_5_1) (fun _ => v0_7_5_2) (by decide)
theorem v1_6_6_1 : Floor4 α 1 6 6 1 124 :=
  floor4_step 1 6 6 1 124 0 75 83 98 94 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_6_1) (fun _ => v1_6_5_1) (fun _ => v1_6_6_0) (fun _ => v0_7_6_1) (by decide)
theorem v1_6_7_0 : Floor4 α 1 6 7 0 151 :=
  floor4_step 1 6 7 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_7_0) (fun _ => v1_6_6_0) (fun _ => floor_zero _) (fun _ => v0_7_7_0) (by decide)
theorem v1_7_0_6 : Floor4 α 1 7 0 6 151 :=
  floor4_step 1 7 0 6 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_0_6) (fun _ => floor_zero _) (fun _ => v1_7_0_5) (fun _ => v0_8_0_6) (by decide)
theorem v1_7_1_5 : Floor4 α 1 7 1 5 134 :=
  floor4_step 1 7 1 5 134 0 83 98 91 102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_1_5) (fun _ => v1_7_0_5) (fun _ => v1_7_1_4) (fun _ => v0_8_1_5) (by decide)
theorem v1_7_2_4 : Floor4 α 1 7 2 4 138 :=
  floor4_step 1 7 2 4 138 0 86 91 95 104 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_2_4) (fun _ => v1_7_1_4) (fun _ => v1_7_2_3) (fun _ => v0_8_2_4) (by decide)
theorem v1_7_3_3 : Floor4 α 1 7 3 3 140 :=
  floor4_step 1 7 3 3 140 66 88 95 95 0 (by decide)
    (fun _ => v0_7_3_3) (fun _ => v1_6_3_3) (fun _ => v1_7_2_3) (fun _ => v1_7_3_2) (fun _ => floor_zero _) (by decide)
theorem v1_7_4_2 : Floor4 α 1 7 4 2 138 :=
  floor4_step 1 7 4 2 138 0 86 95 91 104 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_4_2) (fun _ => v1_7_3_2) (fun _ => v1_7_4_1) (fun _ => v0_8_4_2) (by decide)
theorem v1_7_5_1 : Floor4 α 1 7 5 1 134 :=
  floor4_step 1 7 5 1 134 0 83 91 98 102 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_5_1) (fun _ => v1_7_4_1) (fun _ => v1_7_5_0) (fun _ => v0_8_5_1) (by decide)
theorem v1_7_6_0 : Floor4 α 1 7 6 0 151 :=
  floor4_step 1 7 6 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_6_0) (fun _ => v1_7_5_0) (fun _ => floor_zero _) (fun _ => v0_8_6_0) (by decide)
theorem v1_8_0_5 : Floor4 α 1 8 0 5 151 :=
  floor4_step 1 8 0 5 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_0_5) (fun _ => floor_zero _) (fun _ => v1_8_0_4) (fun _ => v0_9_0_5) (by decide)
theorem v1_8_1_4 : Floor4 α 1 8 1 4 143 :=
  floor4_step 1 8 1 4 143 0 91 98 96 109 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_1_4) (fun _ => v1_8_0_4) (fun _ => v1_8_1_3) (fun _ => v0_9_1_4) (by decide)
theorem v1_8_2_3 : Floor4 α 1 8 2 3 147 :=
  floor4_step 1 8 2 3 147 71 95 96 98 0 (by decide)
    (fun _ => v0_8_2_3) (fun _ => v1_7_2_3) (fun _ => v1_8_1_3) (fun _ => v1_8_2_2) (fun _ => floor_zero _) (by decide)
theorem v1_8_3_2 : Floor4 α 1 8 3 2 147 :=
  floor4_step 1 8 3 2 147 71 95 98 96 0 (by decide)
    (fun _ => v0_8_3_2) (fun _ => v1_7_3_2) (fun _ => v1_8_2_2) (fun _ => v1_8_3_1) (fun _ => floor_zero _) (by decide)
theorem v1_8_4_1 : Floor4 α 1 8 4 1 143 :=
  floor4_step 1 8 4 1 143 0 91 96 98 109 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_4_1) (fun _ => v1_8_3_1) (fun _ => v1_8_4_0) (fun _ => v0_9_4_1) (by decide)
theorem v1_8_5_0 : Floor4 α 1 8 5 0 151 :=
  floor4_step 1 8 5 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_5_0) (fun _ => v1_8_4_0) (fun _ => floor_zero _) (fun _ => v0_9_5_0) (by decide)
theorem v1_9_0_4 : Floor4 α 1 9 0 4 151 :=
  floor4_step 1 9 0 4 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_0_4) (fun _ => floor_zero _) (fun _ => v1_9_0_3) (fun _ => v0_10_0_4) (by decide)
theorem v1_9_1_3 : Floor4 α 1 9 1 3 149 :=
  floor4_step 1 9 1 3 149 0 96 98 98 113 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_1_3) (fun _ => v1_9_0_3) (fun _ => v1_9_1_2) (fun _ => v0_10_1_3) (by decide)
theorem v1_9_2_2 : Floor4 α 1 9 2 2 151 :=
  floor4_step 1 9 2 2 151 0 98 98 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_2_2) (fun _ => v1_9_1_2) (fun _ => v1_9_2_1) (fun _ => v0_10_2_2) (by decide)
theorem v1_9_3_1 : Floor4 α 1 9 3 1 149 :=
  floor4_step 1 9 3 1 149 0 96 98 98 113 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_3_1) (fun _ => v1_9_2_1) (fun _ => v1_9_3_0) (fun _ => v0_10_3_1) (by decide)
theorem v1_9_4_0 : Floor4 α 1 9 4 0 151 :=
  floor4_step 1 9 4 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_8_4_0) (fun _ => v1_9_3_0) (fun _ => floor_zero _) (fun _ => v0_10_4_0) (by decide)
theorem v1_10_0_3 : Floor4 α 1 10 0 3 151 :=
  floor4_step 1 10 0 3 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_0_3) (fun _ => floor_zero _) (fun _ => v1_10_0_2) (fun _ => v0_11_0_3) (by decide)
theorem v1_10_1_2 : Floor4 α 1 10 1 2 151 :=
  floor4_step 1 10 1 2 151 0 98 98 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_1_2) (fun _ => v1_10_0_2) (fun _ => v1_10_1_1) (fun _ => v0_11_1_2) (by decide)
theorem v1_10_2_1 : Floor4 α 1 10 2 1 151 :=
  floor4_step 1 10 2 1 151 0 98 98 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_2_1) (fun _ => v1_10_1_1) (fun _ => v1_10_2_0) (fun _ => v0_11_2_1) (by decide)
theorem v1_10_3_0 : Floor4 α 1 10 3 0 151 :=
  floor4_step 1 10 3 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_3_0) (fun _ => v1_10_2_0) (fun _ => floor_zero _) (fun _ => v0_11_3_0) (by decide)
theorem v2_0_0_11 : Floor4 α 2 0 0 11 130 :=
  floor4_step 2 0 0 11 130 0 0 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_10) (fun _ => v1_1_0_11) (by decide)
theorem v2_0_1_10 : Floor4 α 2 0 1 10 82 :=
  floor4_step 2 0 1 10 82 0 0 82 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_10) (fun _ => v2_0_1_9) (fun _ => v1_1_1_10) (by decide)
theorem v2_0_2_9 : Floor4 α 2 0 2 9 62 :=
  floor4_step 2 0 2 9 62 0 0 49 36 48 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_9) (fun _ => v2_0_2_8) (fun _ => v1_1_2_9) (by decide)
theorem v2_0_3_8 : Floor4 α 2 0 3 8 54 :=
  floor4_step 2 0 3 8 54 0 0 36 32 42 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_8) (fun _ => v2_0_3_7) (fun _ => v1_1_3_8) (by decide)
theorem v2_0_4_7 : Floor4 α 2 0 4 7 51 :=
  floor4_step 2 0 4 7 51 0 0 32 31 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_7) (fun _ => v2_0_4_6) (fun _ => v1_1_4_7) (by decide)
theorem v2_0_5_6 : Floor4 α 2 0 5 6 50 :=
  floor4_step 2 0 5 6 50 0 0 31 31 39 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_6) (fun _ => v2_0_5_5) (fun _ => v1_1_5_6) (by decide)
theorem v2_0_6_5 : Floor4 α 2 0 6 5 50 :=
  floor4_step 2 0 6 5 50 0 0 31 31 39 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_5) (fun _ => v2_0_6_4) (fun _ => v1_1_6_5) (by decide)
theorem v2_0_7_4 : Floor4 α 2 0 7 4 51 :=
  floor4_step 2 0 7 4 51 0 0 31 32 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_4) (fun _ => v2_0_7_3) (fun _ => v1_1_7_4) (by decide)
theorem v2_0_8_3 : Floor4 α 2 0 8 3 54 :=
  floor4_step 2 0 8 3 54 0 0 32 36 42 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_3) (fun _ => v2_0_8_2) (fun _ => v1_1_8_3) (by decide)
theorem v2_0_9_2 : Floor4 α 2 0 9 2 62 :=
  floor4_step 2 0 9 2 62 0 0 36 49 48 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_2) (fun _ => v2_0_9_1) (fun _ => v1_1_9_2) (by decide)
theorem v2_0_10_1 : Floor4 α 2 0 10 1 82 :=
  floor4_step 2 0 10 1 82 0 0 49 82 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_1) (fun _ => v2_0_10_0) (fun _ => v1_1_10_1) (by decide)
theorem v2_0_11_0 : Floor4 α 2 0 11 0 130 :=
  floor4_step 2 0 11 0 130 0 0 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_0) (fun _ => floor_zero _) (fun _ => v1_1_11_0) (by decide)
theorem v2_1_0_10 : Floor4 α 2 1 0 10 130 :=
  floor4_step 2 1 0 10 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_10) (fun _ => floor_zero _) (fun _ => v2_1_0_9) (fun _ => v1_2_0_10) (by decide)
theorem v2_1_1_9 : Floor4 α 2 1 1 9 82 :=
  floor4_step 2 1 1 9 82 0 49 82 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_9) (fun _ => v2_1_0_9) (fun _ => v2_1_1_8) (fun _ => v1_2_1_9) (by decide)
theorem v2_1_2_8 : Floor4 α 2 1 2 8 64 :=
  floor4_step 2 1 2 8 64 0 36 49 38 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_8) (fun _ => v2_1_1_8) (fun _ => v2_1_2_7) (fun _ => v1_2_2_8) (by decide)
theorem v2_1_3_7 : Floor4 α 2 1 3 7 57 :=
  floor4_step 2 1 3 7 57 0 32 38 35 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_7) (fun _ => v2_1_2_7) (fun _ => v2_1_3_6) (fun _ => v1_2_3_7) (by decide)
theorem v2_1_4_6 : Floor4 α 2 1 4 6 55 :=
  floor4_step 2 1 4 6 55 0 31 35 35 42 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_6) (fun _ => v2_1_3_6) (fun _ => v2_1_4_5) (fun _ => v1_2_4_6) (by decide)
theorem v2_1_5_5 : Floor4 α 2 1 5 5 55 :=
  floor4_step 2 1 5 5 55 0 31 35 35 42 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_5) (fun _ => v2_1_4_5) (fun _ => v2_1_5_4) (fun _ => v1_2_5_5) (by decide)
theorem v2_1_6_4 : Floor4 α 2 1 6 4 55 :=
  floor4_step 2 1 6 4 55 0 31 35 35 42 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_4) (fun _ => v2_1_5_4) (fun _ => v2_1_6_3) (fun _ => v1_2_6_4) (by decide)
theorem v2_1_7_3 : Floor4 α 2 1 7 3 57 :=
  floor4_step 2 1 7 3 57 0 32 35 38 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_3) (fun _ => v2_1_6_3) (fun _ => v2_1_7_2) (fun _ => v1_2_7_3) (by decide)
theorem v2_1_8_2 : Floor4 α 2 1 8 2 64 :=
  floor4_step 2 1 8 2 64 0 36 38 49 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_2) (fun _ => v2_1_7_2) (fun _ => v2_1_8_1) (fun _ => v1_2_8_2) (by decide)
theorem v2_1_9_1 : Floor4 α 2 1 9 1 82 :=
  floor4_step 2 1 9 1 82 0 49 49 82 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_1) (fun _ => v2_1_8_1) (fun _ => v2_1_9_0) (fun _ => v1_2_9_1) (by decide)
theorem v2_1_10_0 : Floor4 α 2 1 10 0 130 :=
  floor4_step 2 1 10 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_10_0) (fun _ => v2_1_9_0) (fun _ => floor_zero _) (fun _ => v1_2_10_0) (by decide)
theorem v2_2_0_9 : Floor4 α 2 2 0 9 130 :=
  floor4_step 2 2 0 9 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_9) (fun _ => floor_zero _) (fun _ => v2_2_0_8) (fun _ => v1_3_0_9) (by decide)
theorem v2_2_1_8 : Floor4 α 2 2 1 8 84 :=
  floor4_step 2 2 1 8 84 0 49 82 51 63 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_8) (fun _ => v2_2_0_8) (fun _ => v2_2_1_7) (fun _ => v1_3_1_8) (by decide)
theorem v2_2_2_7 : Floor4 α 2 2 2 7 69 :=
  floor4_step 2 2 2 7 69 0 38 51 43 52 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_7) (fun _ => v2_2_1_7) (fun _ => v2_2_2_6) (fun _ => v1_3_2_7) (by decide)
theorem v2_2_3_6 : Floor4 α 2 2 3 6 66 :=
  floor4_step 2 2 3 6 66 0 35 43 43 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_6) (fun _ => v2_2_2_6) (fun _ => v2_2_3_5) (fun _ => v1_3_3_6) (by decide)
theorem v2_2_4_5 : Floor4 α 2 2 4 5 66 :=
  floor4_step 2 2 4 5 66 0 35 43 44 48 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_5) (fun _ => v2_2_3_5) (fun _ => v2_2_4_4) (fun _ => v1_3_4_5) (by decide)
theorem v2_2_5_4 : Floor4 α 2 2 5 4 66 :=
  floor4_step 2 2 5 4 66 0 35 44 43 48 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_4) (fun _ => v2_2_4_4) (fun _ => v2_2_5_3) (fun _ => v1_3_5_4) (by decide)
theorem v2_2_6_3 : Floor4 α 2 2 6 3 66 :=
  floor4_step 2 2 6 3 66 0 35 43 43 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_3) (fun _ => v2_2_5_3) (fun _ => v2_2_6_2) (fun _ => v1_3_6_3) (by decide)
theorem v2_2_7_2 : Floor4 α 2 2 7 2 69 :=
  floor4_step 2 2 7 2 69 0 38 43 51 52 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_2) (fun _ => v2_2_6_2) (fun _ => v2_2_7_1) (fun _ => v1_3_7_2) (by decide)
theorem v2_2_8_1 : Floor4 α 2 2 8 1 84 :=
  floor4_step 2 2 8 1 84 0 49 51 82 63 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_1) (fun _ => v2_2_7_1) (fun _ => v2_2_8_0) (fun _ => v1_3_8_1) (by decide)
theorem v2_2_9_0 : Floor4 α 2 2 9 0 130 :=
  floor4_step 2 2 9 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_9_0) (fun _ => v2_2_8_0) (fun _ => floor_zero _) (fun _ => v1_3_9_0) (by decide)
theorem v2_3_0_8 : Floor4 α 2 3 0 8 130 :=
  floor4_step 2 3 0 8 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_8) (fun _ => floor_zero _) (fun _ => v2_3_0_7) (fun _ => v1_4_0_8) (by decide)
theorem v2_3_1_7 : Floor4 α 2 3 1 7 91 :=
  floor4_step 2 3 1 7 91 0 51 82 57 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_7) (fun _ => v2_3_0_7) (fun _ => v2_3_1_6) (fun _ => v1_4_1_7) (by decide)
theorem v2_3_2_6 : Floor4 α 2 3 2 6 82 :=
  floor4_step 2 3 2 6 82 0 43 57 54 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_6) (fun _ => v2_3_1_6) (fun _ => v2_3_2_5) (fun _ => v1_4_2_6) (by decide)
theorem v2_3_3_5 : Floor4 α 2 3 3 5 82 :=
  floor4_step 2 3 3 5 82 0 43 54 57 60 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_5) (fun _ => v2_3_2_5) (fun _ => v2_3_3_4) (fun _ => v1_4_3_5) (by decide)
theorem v2_3_4_4 : Floor4 α 2 3 4 4 84 :=
  floor4_step 2 3 4 4 84 0 44 57 57 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_4) (fun _ => v2_3_3_4) (fun _ => v2_3_4_3) (fun _ => v1_4_4_4) (by decide)
theorem v2_3_5_3 : Floor4 α 2 3 5 3 82 :=
  floor4_step 2 3 5 3 82 0 43 57 54 60 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_3) (fun _ => v2_3_4_3) (fun _ => v2_3_5_2) (fun _ => v1_4_5_3) (by decide)
theorem v2_3_6_2 : Floor4 α 2 3 6 2 82 :=
  floor4_step 2 3 6 2 82 0 43 54 57 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_2) (fun _ => v2_3_5_2) (fun _ => v2_3_6_1) (fun _ => v1_4_6_2) (by decide)
theorem v2_3_7_1 : Floor4 α 2 3 7 1 91 :=
  floor4_step 2 3 7 1 91 0 51 57 82 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_7_1) (fun _ => v2_3_6_1) (fun _ => v2_3_7_0) (fun _ => v1_4_7_1) (by decide)
theorem v2_3_8_0 : Floor4 α 2 3 8 0 130 :=
  floor4_step 2 3 8 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_8_0) (fun _ => v2_3_7_0) (fun _ => floor_zero _) (fun _ => v1_4_8_0) (by decide)
theorem v2_4_0_7 : Floor4 α 2 4 0 7 130 :=
  floor4_step 2 4 0 7 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_7) (fun _ => floor_zero _) (fun _ => v2_4_0_6) (fun _ => v1_5_0_7) (by decide)
theorem v2_4_1_6 : Floor4 α 2 4 1 6 100 :=
  floor4_step 2 4 1 6 100 0 57 82 65 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_6) (fun _ => v2_4_0_6) (fun _ => v2_4_1_5) (fun _ => v1_5_1_6) (by decide)
theorem v2_4_2_5 : Floor4 α 2 4 2 5 98 :=
  floor4_step 2 4 2 5 98 0 54 65 68 73 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_5) (fun _ => v2_4_1_5) (fun _ => v2_4_2_4) (fun _ => v1_5_2_5) (by decide)
theorem v2_4_3_4 : Floor4 α 2 4 3 4 102 :=
  floor4_step 2 4 3 4 102 0 57 68 70 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_4) (fun _ => v2_4_2_4) (fun _ => v2_4_3_3) (fun _ => v1_5_3_4) (by decide)
theorem v2_4_4_3 : Floor4 α 2 4 4 3 102 :=
  floor4_step 2 4 4 3 102 0 57 70 68 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_3) (fun _ => v2_4_3_3) (fun _ => v2_4_4_2) (fun _ => v1_5_4_3) (by decide)
theorem v2_4_5_2 : Floor4 α 2 4 5 2 98 :=
  floor4_step 2 4 5 2 98 0 54 68 65 73 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_2) (fun _ => v2_4_4_2) (fun _ => v2_4_5_1) (fun _ => v1_5_5_2) (by decide)
theorem v2_4_6_1 : Floor4 α 2 4 6 1 100 :=
  floor4_step 2 4 6 1 100 0 57 65 82 75 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_6_1) (fun _ => v2_4_5_1) (fun _ => v2_4_6_0) (fun _ => v1_5_6_1) (by decide)
theorem v2_4_7_0 : Floor4 α 2 4 7 0 130 :=
  floor4_step 2 4 7 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_7_0) (fun _ => v2_4_6_0) (fun _ => floor_zero _) (fun _ => v1_5_7_0) (by decide)
theorem v2_5_0_6 : Floor4 α 2 5 0 6 130 :=
  floor4_step 2 5 0 6 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_6) (fun _ => floor_zero _) (fun _ => v2_5_0_5) (fun _ => v1_6_0_6) (by decide)
theorem v2_5_1_5 : Floor4 α 2 5 1 5 111 :=
  floor4_step 2 5 1 5 111 0 65 82 73 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_5) (fun _ => v2_5_0_5) (fun _ => v2_5_1_4) (fun _ => v1_6_1_5) (by decide)
theorem v2_5_2_4 : Floor4 α 2 5 2 4 115 :=
  floor4_step 2 5 2 4 115 0 68 73 78 86 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_4) (fun _ => v2_5_1_4) (fun _ => v2_5_2_3) (fun _ => v1_6_2_4) (by decide)
theorem v2_5_3_3 : Floor4 α 2 5 3 3 117 :=
  floor4_step 2 5 3 3 117 0 70 78 78 88 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_3) (fun _ => v2_5_2_3) (fun _ => v2_5_3_2) (fun _ => v1_6_3_3) (by decide)
theorem v2_5_4_2 : Floor4 α 2 5 4 2 115 :=
  floor4_step 2 5 4 2 115 0 68 78 73 86 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_2) (fun _ => v2_5_3_2) (fun _ => v2_5_4_1) (fun _ => v1_6_4_2) (by decide)
theorem v2_5_5_1 : Floor4 α 2 5 5 1 111 :=
  floor4_step 2 5 5 1 111 0 65 73 82 83 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_1) (fun _ => v2_5_4_1) (fun _ => v2_5_5_0) (fun _ => v1_6_5_1) (by decide)
theorem v2_5_6_0 : Floor4 α 2 5 6 0 130 :=
  floor4_step 2 5 6 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_6_0) (fun _ => v2_5_5_0) (fun _ => floor_zero _) (fun _ => v1_6_6_0) (by decide)
theorem v2_6_0_5 : Floor4 α 2 6 0 5 130 :=
  floor4_step 2 6 0 5 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_5) (fun _ => floor_zero _) (fun _ => v2_6_0_4) (fun _ => v1_7_0_5) (by decide)
theorem v2_6_1_4 : Floor4 α 2 6 1 4 120 :=
  floor4_step 2 6 1 4 120 0 73 82 79 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_4) (fun _ => v2_6_0_4) (fun _ => v2_6_1_3) (fun _ => v1_7_1_4) (by decide)
theorem v2_6_2_3 : Floor4 α 2 6 2 3 126 :=
  floor4_step 2 6 2 3 126 0 78 79 82 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_3) (fun _ => v2_6_1_3) (fun _ => v2_6_2_2) (fun _ => v1_7_2_3) (by decide)
theorem v2_6_3_2 : Floor4 α 2 6 3 2 126 :=
  floor4_step 2 6 3 2 126 0 78 82 79 95 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_2) (fun _ => v2_6_2_2) (fun _ => v2_6_3_1) (fun _ => v1_7_3_2) (by decide)
theorem v2_6_4_1 : Floor4 α 2 6 4 1 120 :=
  floor4_step 2 6 4 1 120 0 73 79 82 91 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_4_1) (fun _ => v2_6_3_1) (fun _ => v2_6_4_0) (fun _ => v1_7_4_1) (by decide)
theorem v2_6_5_0 : Floor4 α 2 6 5 0 130 :=
  floor4_step 2 6 5 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_5_0) (fun _ => v2_6_4_0) (fun _ => floor_zero _) (fun _ => v1_7_5_0) (by decide)
theorem v2_7_0_4 : Floor4 α 2 7 0 4 130 :=
  floor4_step 2 7 0 4 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_4) (fun _ => floor_zero _) (fun _ => v2_7_0_3) (fun _ => v1_8_0_4) (by decide)
theorem v2_7_1_3 : Floor4 α 2 7 1 3 127 :=
  floor4_step 2 7 1 3 127 0 79 82 82 96 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_3) (fun _ => v2_7_0_3) (fun _ => v2_7_1_2) (fun _ => v1_8_1_3) (by decide)
theorem v2_7_2_2 : Floor4 α 2 7 2 2 130 :=
  floor4_step 2 7 2 2 130 0 82 82 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_2_2) (fun _ => v2_7_1_2) (fun _ => v2_7_2_1) (fun _ => v1_8_2_2) (by decide)
theorem v2_7_3_1 : Floor4 α 2 7 3 1 127 :=
  floor4_step 2 7 3 1 127 0 79 82 82 96 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_3_1) (fun _ => v2_7_2_1) (fun _ => v2_7_3_0) (fun _ => v1_8_3_1) (by decide)
theorem v2_7_4_0 : Floor4 α 2 7 4 0 130 :=
  floor4_step 2 7 4 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_4_0) (fun _ => v2_7_3_0) (fun _ => floor_zero _) (fun _ => v1_8_4_0) (by decide)
theorem v2_8_0_3 : Floor4 α 2 8 0 3 130 :=
  floor4_step 2 8 0 3 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_3) (fun _ => floor_zero _) (fun _ => v2_8_0_2) (fun _ => v1_9_0_3) (by decide)
theorem v2_8_1_2 : Floor4 α 2 8 1 2 130 :=
  floor4_step 2 8 1 2 130 0 82 82 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_1_2) (fun _ => v2_8_0_2) (fun _ => v2_8_1_1) (fun _ => v1_9_1_2) (by decide)
theorem v2_8_2_1 : Floor4 α 2 8 2 1 130 :=
  floor4_step 2 8 2 1 130 0 82 82 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_2_1) (fun _ => v2_8_1_1) (fun _ => v2_8_2_0) (fun _ => v1_9_2_1) (by decide)
theorem v2_8_3_0 : Floor4 α 2 8 3 0 130 :=
  floor4_step 2 8 3 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_3_0) (fun _ => v2_8_2_0) (fun _ => floor_zero _) (fun _ => v1_9_3_0) (by decide)
theorem v2_9_0_2 : Floor4 α 2 9 0 2 130 :=
  floor4_step 2 9 0 2 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_0_2) (fun _ => floor_zero _) (fun _ => v2_9_0_1) (fun _ => v1_10_0_2) (by decide)
theorem v2_9_1_1 : Floor4 α 2 9 1 1 130 :=
  floor4_step 2 9 1 1 130 0 82 82 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_1_1) (fun _ => v2_9_0_1) (fun _ => v2_9_1_0) (fun _ => v1_10_1_1) (by decide)
theorem v2_9_2_0 : Floor4 α 2 9 2 0 130 :=
  floor4_step 2 9 2 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_2_0) (fun _ => v2_9_1_0) (fun _ => floor_zero _) (fun _ => v1_10_2_0) (by decide)
theorem v2_10_0_1 : Floor4 α 2 10 0 1 130 :=
  floor4_step 2 10 0 1 130 0 82 0 82 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_9_0_1) (fun _ => floor_zero _) (fun _ => v2_10_0_0) (fun _ => v1_11_0_1) (by decide)
theorem v2_10_1_0 : Floor4 α 2 10 1 0 130 :=
  floor4_step 2 10 1 0 130 0 82 82 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_9_1_0) (fun _ => v2_10_0_0) (fun _ => floor_zero _) (fun _ => v1_11_1_0) (by decide)
theorem v3_0_0_9 : Floor4 α 3 0 0 9 108 :=
  floor4_step 3 0 0 9 108 0 0 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_8) (fun _ => v2_1_0_9) (by decide)
theorem v3_0_1_8 : Floor4 α 3 0 1 8 65 :=
  floor4_step 3 0 1 8 65 0 0 65 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_8) (fun _ => v3_0_1_7) (fun _ => v2_1_1_8) (by decide)
theorem v3_0_2_7 : Floor4 α 3 0 2 7 51 :=
  floor4_step 3 0 2 7 51 0 0 36 30 38 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_7) (fun _ => v3_0_2_6) (fun _ => v2_1_2_7) (by decide)
theorem v3_0_3_6 : Floor4 α 3 0 3 6 49 :=
  floor4_step 3 0 3 6 49 0 0 30 31 35 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_6) (fun _ => v3_0_3_5) (fun _ => v2_1_3_6) (by decide)
theorem v3_0_4_5 : Floor4 α 3 0 4 5 49 :=
  floor4_step 3 0 4 5 49 0 0 31 31 35 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_5) (fun _ => v3_0_4_4) (fun _ => v2_1_4_5) (by decide)
theorem v3_0_5_4 : Floor4 α 3 0 5 4 49 :=
  floor4_step 3 0 5 4 49 0 0 31 31 35 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_4) (fun _ => v3_0_5_3) (fun _ => v2_1_5_4) (by decide)
theorem v3_0_6_3 : Floor4 α 3 0 6 3 49 :=
  floor4_step 3 0 6 3 49 0 0 31 30 35 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_3) (fun _ => v3_0_6_2) (fun _ => v2_1_6_3) (by decide)
theorem v3_0_7_2 : Floor4 α 3 0 7 2 51 :=
  floor4_step 3 0 7 2 51 0 0 30 36 38 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_2) (fun _ => v3_0_7_1) (fun _ => v2_1_7_2) (by decide)
theorem v3_0_8_1 : Floor4 α 3 0 8 1 65 :=
  floor4_step 3 0 8 1 65 0 0 36 65 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_1) (fun _ => v3_0_8_0) (fun _ => v2_1_8_1) (by decide)
theorem v3_0_9_0 : Floor4 α 3 0 9 0 108 :=
  floor4_step 3 0 9 0 108 0 0 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_0) (fun _ => floor_zero _) (fun _ => v2_1_9_0) (by decide)
theorem v3_1_0_8 : Floor4 α 3 1 0 8 108 :=
  floor4_step 3 1 0 8 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_8) (fun _ => floor_zero _) (fun _ => v3_1_0_7) (fun _ => v2_2_0_8) (by decide)
theorem v3_1_1_7 : Floor4 α 3 1 1 7 69 :=
  floor4_step 3 1 1 7 69 0 36 65 40 51 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_7) (fun _ => v3_1_0_7) (fun _ => v3_1_1_6) (fun _ => v2_2_1_7) (by decide)
theorem v3_1_2_6 : Floor4 α 3 1 2 6 59 :=
  floor4_step 3 1 2 6 59 0 30 40 37 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_6) (fun _ => v3_1_1_6) (fun _ => v3_1_2_5) (fun _ => v2_2_2_6) (by decide)
theorem v3_1_3_5 : Floor4 α 3 1 3 5 60 :=
  floor4_step 3 1 3 5 60 0 31 37 40 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_5) (fun _ => v3_1_2_5) (fun _ => v3_1_3_4) (fun _ => v2_2_3_5) (by decide)
theorem v3_1_4_4 : Floor4 α 3 1 4 4 62 :=
  floor4_step 3 1 4 4 62 0 31 40 40 44 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_4) (fun _ => v3_1_3_4) (fun _ => v3_1_4_3) (fun _ => v2_2_4_4) (by decide)
theorem v3_1_5_3 : Floor4 α 3 1 5 3 60 :=
  floor4_step 3 1 5 3 60 0 31 40 37 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_3) (fun _ => v3_1_4_3) (fun _ => v3_1_5_2) (fun _ => v2_2_5_3) (by decide)
theorem v3_1_6_2 : Floor4 α 3 1 6 2 59 :=
  floor4_step 3 1 6 2 59 0 30 37 40 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_2) (fun _ => v3_1_5_2) (fun _ => v3_1_6_1) (fun _ => v2_2_6_2) (by decide)
theorem v3_1_7_1 : Floor4 α 3 1 7 1 69 :=
  floor4_step 3 1 7 1 69 0 36 40 65 51 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_1) (fun _ => v3_1_6_1) (fun _ => v3_1_7_0) (fun _ => v2_2_7_1) (by decide)
theorem v3_1_8_0 : Floor4 α 3 1 8 0 108 :=
  floor4_step 3 1 8 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_8_0) (fun _ => v3_1_7_0) (fun _ => floor_zero _) (fun _ => v2_2_8_0) (by decide)
theorem v3_2_0_7 : Floor4 α 3 2 0 7 108 :=
  floor4_step 3 2 0 7 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_7) (fun _ => floor_zero _) (fun _ => v3_2_0_6) (fun _ => v2_3_0_7) (by decide)
theorem v3_2_1_6 : Floor4 α 3 2 1 6 78 :=
  floor4_step 3 2 1 6 78 0 40 65 48 57 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_6) (fun _ => v3_2_0_6) (fun _ => v3_2_1_5) (fun _ => v2_3_1_6) (by decide)
theorem v3_2_2_5 : Floor4 α 3 2 2 5 75 :=
  floor4_step 3 2 2 5 75 0 37 48 50 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_5) (fun _ => v3_2_1_5) (fun _ => v3_2_2_4) (fun _ => v2_3_2_5) (by decide)
theorem v3_2_3_4 : Floor4 α 3 2 3 4 79 :=
  floor4_step 3 2 3 4 79 0 40 50 53 57 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_4) (fun _ => v3_2_2_4) (fun _ => v3_2_3_3) (fun _ => v2_3_3_4) (by decide)
theorem v3_2_4_3 : Floor4 α 3 2 4 3 79 :=
  floor4_step 3 2 4 3 79 0 40 53 50 57 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_3) (fun _ => v3_2_3_3) (fun _ => v3_2_4_2) (fun _ => v2_3_4_3) (by decide)
theorem v3_2_5_2 : Floor4 α 3 2 5 2 75 :=
  floor4_step 3 2 5 2 75 0 37 50 48 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_2) (fun _ => v3_2_4_2) (fun _ => v3_2_5_1) (fun _ => v2_3_5_2) (by decide)
theorem v3_2_6_1 : Floor4 α 3 2 6 1 78 :=
  floor4_step 3 2 6 1 78 0 40 48 65 57 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_1) (fun _ => v3_2_5_1) (fun _ => v3_2_6_0) (fun _ => v2_3_6_1) (by decide)
theorem v3_2_7_0 : Floor4 α 3 2 7 0 108 :=
  floor4_step 3 2 7 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_7_0) (fun _ => v3_2_6_0) (fun _ => floor_zero _) (fun _ => v2_3_7_0) (by decide)
theorem v3_3_0_6 : Floor4 α 3 3 0 6 108 :=
  floor4_step 3 3 0 6 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_6) (fun _ => floor_zero _) (fun _ => v3_3_0_5) (fun _ => v2_4_0_6) (by decide)
theorem v3_3_1_5 : Floor4 α 3 3 1 5 88 :=
  floor4_step 3 3 1 5 88 0 48 65 56 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_5) (fun _ => v3_3_0_5) (fun _ => v3_3_1_4) (fun _ => v2_4_1_5) (by decide)
theorem v3_3_2_4 : Floor4 α 3 3 2 4 91 :=
  floor4_step 3 3 2 4 91 0 50 56 60 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_4) (fun _ => v3_3_1_4) (fun _ => v3_3_2_3) (fun _ => v2_4_2_4) (by decide)
theorem v3_3_3_3 : Floor4 α 3 3 3 3 94 :=
  floor4_step 3 3 3 3 94 0 53 60 60 70 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_3) (fun _ => v3_3_2_3) (fun _ => v3_3_3_2) (fun _ => v2_4_3_3) (by decide)
theorem v3_3_4_2 : Floor4 α 3 3 4 2 91 :=
  floor4_step 3 3 4 2 91 0 50 60 56 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_2) (fun _ => v3_3_3_2) (fun _ => v3_3_4_1) (fun _ => v2_4_4_2) (by decide)
theorem v3_3_5_1 : Floor4 α 3 3 5 1 88 :=
  floor4_step 3 3 5 1 88 0 48 56 65 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_5_1) (fun _ => v3_3_4_1) (fun _ => v3_3_5_0) (fun _ => v2_4_5_1) (by decide)
theorem v3_3_6_0 : Floor4 α 3 3 6 0 108 :=
  floor4_step 3 3 6 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_6_0) (fun _ => v3_3_5_0) (fun _ => floor_zero _) (fun _ => v2_4_6_0) (by decide)
theorem v3_4_0_5 : Floor4 α 3 4 0 5 108 :=
  floor4_step 3 4 0 5 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_5) (fun _ => floor_zero _) (fun _ => v3_4_0_4) (fun _ => v2_5_0_5) (by decide)
theorem v3_4_1_4 : Floor4 α 3 4 1 4 98 :=
  floor4_step 3 4 1 4 98 0 56 65 62 73 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_4) (fun _ => v3_4_0_4) (fun _ => v3_4_1_3) (fun _ => v2_5_1_4) (by decide)
theorem v3_4_2_3 : Floor4 α 3 4 2 3 103 :=
  floor4_step 3 4 2 3 103 0 60 62 65 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_3) (fun _ => v3_4_1_3) (fun _ => v3_4_2_2) (fun _ => v2_5_2_3) (by decide)
theorem v3_4_3_2 : Floor4 α 3 4 3 2 103 :=
  floor4_step 3 4 3 2 103 0 60 65 62 78 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_2) (fun _ => v3_4_2_2) (fun _ => v3_4_3_1) (fun _ => v2_5_3_2) (by decide)
theorem v3_4_4_1 : Floor4 α 3 4 4 1 98 :=
  floor4_step 3 4 4 1 98 0 56 62 65 73 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_4_1) (fun _ => v3_4_3_1) (fun _ => v3_4_4_0) (fun _ => v2_5_4_1) (by decide)
theorem v3_4_5_0 : Floor4 α 3 4 5 0 108 :=
  floor4_step 3 4 5 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_5_0) (fun _ => v3_4_4_0) (fun _ => floor_zero _) (fun _ => v2_5_5_0) (by decide)
theorem v3_5_0_4 : Floor4 α 3 5 0 4 108 :=
  floor4_step 3 5 0 4 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_4) (fun _ => floor_zero _) (fun _ => v3_5_0_3) (fun _ => v2_6_0_4) (by decide)
theorem v3_5_1_3 : Floor4 α 3 5 1 3 105 :=
  floor4_step 3 5 1 3 105 0 62 65 65 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_3) (fun _ => v3_5_0_3) (fun _ => v3_5_1_2) (fun _ => v2_6_1_3) (by decide)
theorem v3_5_2_2 : Floor4 α 3 5 2 2 108 :=
  floor4_step 3 5 2 2 108 0 65 65 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_2) (fun _ => v3_5_1_2) (fun _ => v3_5_2_1) (fun _ => v2_6_2_2) (by decide)
theorem v3_5_3_1 : Floor4 α 3 5 3 1 105 :=
  floor4_step 3 5 3 1 105 0 62 65 65 79 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_1) (fun _ => v3_5_2_1) (fun _ => v3_5_3_0) (fun _ => v2_6_3_1) (by decide)
theorem v3_5_4_0 : Floor4 α 3 5 4 0 108 :=
  floor4_step 3 5 4 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_4_0) (fun _ => v3_5_3_0) (fun _ => floor_zero _) (fun _ => v2_6_4_0) (by decide)
theorem v3_6_0_3 : Floor4 α 3 6 0 3 108 :=
  floor4_step 3 6 0 3 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_3) (fun _ => floor_zero _) (fun _ => v3_6_0_2) (fun _ => v2_7_0_3) (by decide)
theorem v3_6_1_2 : Floor4 α 3 6 1 2 108 :=
  floor4_step 3 6 1 2 108 0 65 65 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_2) (fun _ => v3_6_0_2) (fun _ => v3_6_1_1) (fun _ => v2_7_1_2) (by decide)
theorem v3_6_2_1 : Floor4 α 3 6 2 1 108 :=
  floor4_step 3 6 2 1 108 0 65 65 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_2_1) (fun _ => v3_6_1_1) (fun _ => v3_6_2_0) (fun _ => v2_7_2_1) (by decide)
theorem v3_6_3_0 : Floor4 α 3 6 3 0 108 :=
  floor4_step 3 6 3 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_3_0) (fun _ => v3_6_2_0) (fun _ => floor_zero _) (fun _ => v2_7_3_0) (by decide)
theorem v3_7_0_2 : Floor4 α 3 7 0 2 108 :=
  floor4_step 3 7 0 2 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_0_2) (fun _ => floor_zero _) (fun _ => v3_7_0_1) (fun _ => v2_8_0_2) (by decide)
theorem v3_7_1_1 : Floor4 α 3 7 1 1 108 :=
  floor4_step 3 7 1 1 108 0 65 65 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_1_1) (fun _ => v3_7_0_1) (fun _ => v3_7_1_0) (fun _ => v2_8_1_1) (by decide)
theorem v3_7_2_0 : Floor4 α 3 7 2 0 108 :=
  floor4_step 3 7 2 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_2_0) (fun _ => v3_7_1_0) (fun _ => floor_zero _) (fun _ => v2_8_2_0) (by decide)
theorem v3_8_0_1 : Floor4 α 3 8 0 1 108 :=
  floor4_step 3 8 0 1 108 0 65 0 65 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_0_1) (fun _ => floor_zero _) (fun _ => v3_8_0_0) (fun _ => v2_9_0_1) (by decide)
theorem v3_8_1_0 : Floor4 α 3 8 1 0 108 :=
  floor4_step 3 8 1 0 108 0 65 65 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_1_0) (fun _ => v3_8_0_0) (fun _ => floor_zero _) (fun _ => v2_9_1_0) (by decide)
theorem v3_9_0_0 : Floor4 α 3 9 0 0 108 :=
  floor4_step 3 9 0 0 108 0 65 0 0 82 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_8_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_10_0_0) (by decide)
theorem v4_0_0_7 : Floor4 α 4 0 0 7 87 :=
  floor4_step 4 0 0 7 87 0 0 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_6) (fun _ => v3_1_0_7) (by decide)
theorem v4_0_1_6 : Floor4 α 4 0 1 6 57 :=
  floor4_step 4 0 1 6 57 0 0 49 32 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_6) (fun _ => v4_0_1_5) (fun _ => v3_1_1_6) (by decide)
theorem v4_0_2_5 : Floor4 α 4 0 2 5 53 :=
  floor4_step 4 0 2 5 53 0 0 32 34 37 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_5) (fun _ => v4_0_2_4) (fun _ => v3_1_2_5) (by decide)
theorem v4_0_3_4 : Floor4 α 4 0 3 4 58 :=
  floor4_step 4 0 3 4 58 0 0 34 38 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_4) (fun _ => v4_0_3_3) (fun _ => v3_1_3_4) (by decide)
theorem v4_0_4_3 : Floor4 α 4 0 4 3 58 :=
  floor4_step 4 0 4 3 58 0 0 38 34 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_3) (fun _ => v4_0_4_2) (fun _ => v3_1_4_3) (by decide)
theorem v4_0_5_2 : Floor4 α 4 0 5 2 53 :=
  floor4_step 4 0 5 2 53 0 0 34 32 37 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_2) (fun _ => v4_0_5_1) (fun _ => v3_1_5_2) (by decide)
theorem v4_0_6_1 : Floor4 α 4 0 6 1 57 :=
  floor4_step 4 0 6 1 57 0 0 32 49 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_1) (fun _ => v4_0_6_0) (fun _ => v3_1_6_1) (by decide)
theorem v4_0_7_0 : Floor4 α 4 0 7 0 87 :=
  floor4_step 4 0 7 0 87 0 0 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_0) (fun _ => floor_zero _) (fun _ => v3_1_7_0) (by decide)
theorem v4_1_0_6 : Floor4 α 4 1 0 6 87 :=
  floor4_step 4 1 0 6 87 0 49 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_6) (fun _ => floor_zero _) (fun _ => v4_1_0_5) (fun _ => v3_2_0_6) (by decide)
theorem v4_1_1_5 : Floor4 α 4 1 1 5 67 :=
  floor4_step 4 1 1 5 67 0 32 49 40 48 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_5) (fun _ => v4_1_0_5) (fun _ => v4_1_1_4) (fun _ => v3_2_1_5) (by decide)
theorem v4_1_2_4 : Floor4 α 4 1 2 4 69 :=
  floor4_step 4 1 2 4 69 0 34 40 44 50 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_4) (fun _ => v4_1_1_4) (fun _ => v4_1_2_3) (fun _ => v3_2_2_4) (by decide)
theorem v4_1_3_3 : Floor4 α 4 1 3 3 73 :=
  floor4_step 4 1 3 3 73 0 38 44 44 53 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_3) (fun _ => v4_1_2_3) (fun _ => v4_1_3_2) (fun _ => v3_2_3_3) (by decide)
theorem v4_1_4_2 : Floor4 α 4 1 4 2 69 :=
  floor4_step 4 1 4 2 69 0 34 44 40 50 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_2) (fun _ => v4_1_3_2) (fun _ => v4_1_4_1) (fun _ => v3_2_4_2) (by decide)
theorem v4_1_5_1 : Floor4 α 4 1 5 1 67 :=
  floor4_step 4 1 5 1 67 0 32 40 49 48 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_1) (fun _ => v4_1_4_1) (fun _ => v4_1_5_0) (fun _ => v3_2_5_1) (by decide)
theorem v4_1_6_0 : Floor4 α 4 1 6 0 87 :=
  floor4_step 4 1 6 0 87 0 49 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_6_0) (fun _ => v4_1_5_0) (fun _ => floor_zero _) (fun _ => v3_2_6_0) (by decide)
theorem v4_2_0_5 : Floor4 α 4 2 0 5 87 :=
  floor4_step 4 2 0 5 87 0 49 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_5) (fun _ => floor_zero _) (fun _ => v4_2_0_4) (fun _ => v3_3_0_5) (by decide)
theorem v4_2_1_4 : Floor4 α 4 2 1 4 77 :=
  floor4_step 4 2 1 4 77 0 40 49 46 56 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_4) (fun _ => v4_2_0_4) (fun _ => v4_2_1_3) (fun _ => v3_3_1_4) (by decide)
theorem v4_2_2_3 : Floor4 α 4 2 2 3 81 :=
  floor4_step 4 2 2 3 81 0 44 46 49 60 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_3) (fun _ => v4_2_1_3) (fun _ => v4_2_2_2) (fun _ => v3_3_2_3) (by decide)
theorem v4_2_3_2 : Floor4 α 4 2 3 2 81 :=
  floor4_step 4 2 3 2 81 0 44 49 46 60 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_2) (fun _ => v4_2_2_2) (fun _ => v4_2_3_1) (fun _ => v3_3_3_2) (by decide)
theorem v4_2_4_1 : Floor4 α 4 2 4 1 77 :=
  floor4_step 4 2 4 1 77 0 40 46 49 56 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_1) (fun _ => v4_2_3_1) (fun _ => v4_2_4_0) (fun _ => v3_3_4_1) (by decide)
theorem v4_2_5_0 : Floor4 α 4 2 5 0 87 :=
  floor4_step 4 2 5 0 87 0 49 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_5_0) (fun _ => v4_2_4_0) (fun _ => floor_zero _) (fun _ => v3_3_5_0) (by decide)
theorem v4_3_0_4 : Floor4 α 4 3 0 4 87 :=
  floor4_step 4 3 0 4 87 0 49 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_4) (fun _ => floor_zero _) (fun _ => v4_3_0_3) (fun _ => v3_4_0_4) (by decide)
theorem v4_3_1_3 : Floor4 α 4 3 1 3 83 :=
  floor4_step 4 3 1 3 83 0 46 49 49 62 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_3) (fun _ => v4_3_0_3) (fun _ => v4_3_1_2) (fun _ => v3_4_1_3) (by decide)
theorem v4_3_2_2 : Floor4 α 4 3 2 2 87 :=
  floor4_step 4 3 2 2 87 0 49 49 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_2) (fun _ => v4_3_1_2) (fun _ => v4_3_2_1) (fun _ => v3_4_2_2) (by decide)
theorem v4_3_3_1 : Floor4 α 4 3 3 1 83 :=
  floor4_step 4 3 3 1 83 0 46 49 49 62 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_3_1) (fun _ => v4_3_2_1) (fun _ => v4_3_3_0) (fun _ => v3_4_3_1) (by decide)
theorem v4_3_4_0 : Floor4 α 4 3 4 0 87 :=
  floor4_step 4 3 4 0 87 0 49 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_4_0) (fun _ => v4_3_3_0) (fun _ => floor_zero _) (fun _ => v3_4_4_0) (by decide)
theorem v4_4_0_3 : Floor4 α 4 4 0 3 87 :=
  floor4_step 4 4 0 3 87 0 49 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_3) (fun _ => floor_zero _) (fun _ => v4_4_0_2) (fun _ => v3_5_0_3) (by decide)
theorem v4_4_1_2 : Floor4 α 4 4 1 2 87 :=
  floor4_step 4 4 1 2 87 0 49 49 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_2) (fun _ => v4_4_0_2) (fun _ => v4_4_1_1) (fun _ => v3_5_1_2) (by decide)
theorem v4_4_2_1 : Floor4 α 4 4 2 1 87 :=
  floor4_step 4 4 2 1 87 0 49 49 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_2_1) (fun _ => v4_4_1_1) (fun _ => v4_4_2_0) (fun _ => v3_5_2_1) (by decide)
theorem v4_4_3_0 : Floor4 α 4 4 3 0 87 :=
  floor4_step 4 4 3 0 87 0 49 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_3_0) (fun _ => v4_4_2_0) (fun _ => floor_zero _) (fun _ => v3_5_3_0) (by decide)
theorem v4_5_0_2 : Floor4 α 4 5 0 2 87 :=
  floor4_step 4 5 0 2 87 0 49 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_2) (fun _ => floor_zero _) (fun _ => v4_5_0_1) (fun _ => v3_6_0_2) (by decide)
theorem v4_5_1_1 : Floor4 α 4 5 1 1 87 :=
  floor4_step 4 5 1 1 87 0 49 49 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_1) (fun _ => v4_5_0_1) (fun _ => v4_5_1_0) (fun _ => v3_6_1_1) (by decide)
theorem v4_5_2_0 : Floor4 α 4 5 2 0 87 :=
  floor4_step 4 5 2 0 87 0 49 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_2_0) (fun _ => v4_5_1_0) (fun _ => floor_zero _) (fun _ => v3_6_2_0) (by decide)
theorem v4_6_0_1 : Floor4 α 4 6 0 1 87 :=
  floor4_step 4 6 0 1 87 0 49 0 49 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_0_1) (fun _ => floor_zero _) (fun _ => v4_6_0_0) (fun _ => v3_7_0_1) (by decide)
theorem v4_6_1_0 : Floor4 α 4 6 1 0 87 :=
  floor4_step 4 6 1 0 87 0 49 49 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_1_0) (fun _ => v4_6_0_0) (fun _ => floor_zero _) (fun _ => v3_7_1_0) (by decide)
theorem v4_7_0_0 : Floor4 α 4 7 0 0 87 :=
  floor4_step 4 7 0 0 87 0 49 0 0 65 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_6_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_8_0_0) (by decide)
theorem v5_0_0_5 : Floor4 α 5 0 0 5 67 :=
  floor4_step 5 0 0 5 67 0 0 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_4) (fun _ => v4_1_0_5) (by decide)
theorem v5_0_1_4 : Floor4 α 5 0 1 4 57 :=
  floor4_step 5 0 1 4 57 0 0 36 32 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_4) (fun _ => v5_0_1_3) (fun _ => v4_1_1_4) (by decide)
theorem v5_0_2_3 : Floor4 α 5 0 2 3 62 :=
  floor4_step 5 0 2 3 62 0 0 32 36 44 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_3) (fun _ => v5_0_2_2) (fun _ => v4_1_2_3) (by decide)
theorem v5_0_3_2 : Floor4 α 5 0 3 2 62 :=
  floor4_step 5 0 3 2 62 0 0 36 32 44 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_2) (fun _ => v5_0_3_1) (fun _ => v4_1_3_2) (by decide)
theorem v5_0_4_1 : Floor4 α 5 0 4 1 57 :=
  floor4_step 5 0 4 1 57 0 0 32 36 40 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_1) (fun _ => v5_0_4_0) (fun _ => v4_1_4_1) (by decide)
theorem v5_0_5_0 : Floor4 α 5 0 5 0 67 :=
  floor4_step 5 0 5 0 67 0 0 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_0) (fun _ => floor_zero _) (fun _ => v4_1_5_0) (by decide)
theorem v5_1_0_4 : Floor4 α 5 1 0 4 67 :=
  floor4_step 5 1 0 4 67 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_4) (fun _ => floor_zero _) (fun _ => v5_1_0_3) (fun _ => v4_2_0_4) (by decide)
theorem v5_1_1_3 : Floor4 α 5 1 1 3 64 :=
  floor4_step 5 1 1 3 64 0 32 36 36 46 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_3) (fun _ => v5_1_0_3) (fun _ => v5_1_1_2) (fun _ => v4_2_1_3) (by decide)
theorem v5_1_2_2 : Floor4 α 5 1 2 2 67 :=
  floor4_step 5 1 2 2 67 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_2) (fun _ => v5_1_1_2) (fun _ => v5_1_2_1) (fun _ => v4_2_2_2) (by decide)
theorem v5_1_3_1 : Floor4 α 5 1 3 1 64 :=
  floor4_step 5 1 3 1 64 0 32 36 36 46 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_1) (fun _ => v5_1_2_1) (fun _ => v5_1_3_0) (fun _ => v4_2_3_1) (by decide)
theorem v5_1_4_0 : Floor4 α 5 1 4 0 67 :=
  floor4_step 5 1 4 0 67 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_4_0) (fun _ => v5_1_3_0) (fun _ => floor_zero _) (fun _ => v4_2_4_0) (by decide)
theorem v5_2_0_3 : Floor4 α 5 2 0 3 67 :=
  floor4_step 5 2 0 3 67 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_3) (fun _ => floor_zero _) (fun _ => v5_2_0_2) (fun _ => v4_3_0_3) (by decide)
theorem v5_2_1_2 : Floor4 α 5 2 1 2 67 :=
  floor4_step 5 2 1 2 67 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_2) (fun _ => v5_2_0_2) (fun _ => v5_2_1_1) (fun _ => v4_3_1_2) (by decide)
theorem v5_2_2_1 : Floor4 α 5 2 2 1 67 :=
  floor4_step 5 2 2 1 67 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_1) (fun _ => v5_2_1_1) (fun _ => v5_2_2_0) (fun _ => v4_3_2_1) (by decide)
theorem v5_2_3_0 : Floor4 α 5 2 3 0 67 :=
  floor4_step 5 2 3 0 67 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_3_0) (fun _ => v5_2_2_0) (fun _ => floor_zero _) (fun _ => v4_3_3_0) (by decide)
theorem v5_3_0_2 : Floor4 α 5 3 0 2 67 :=
  floor4_step 5 3 0 2 67 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_2) (fun _ => floor_zero _) (fun _ => v5_3_0_1) (fun _ => v4_4_0_2) (by decide)
theorem v5_3_1_1 : Floor4 α 5 3 1 1 67 :=
  floor4_step 5 3 1 1 67 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_1_1) (fun _ => v5_3_0_1) (fun _ => v5_3_1_0) (fun _ => v4_4_1_1) (by decide)
theorem v5_3_2_0 : Floor4 α 5 3 2 0 67 :=
  floor4_step 5 3 2 0 67 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_2_0) (fun _ => v5_3_1_0) (fun _ => floor_zero _) (fun _ => v4_4_2_0) (by decide)
theorem v5_4_0_1 : Floor4 α 5 4 0 1 67 :=
  floor4_step 5 4 0 1 67 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_0_1) (fun _ => floor_zero _) (fun _ => v5_4_0_0) (fun _ => v4_5_0_1) (by decide)
theorem v5_4_1_0 : Floor4 α 5 4 1 0 67 :=
  floor4_step 5 4 1 0 67 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_1_0) (fun _ => v5_4_0_0) (fun _ => floor_zero _) (fun _ => v4_5_1_0) (by decide)
theorem v5_5_0_0 : Floor4 α 5 5 0 0 67 :=
  floor4_step 5 5 0 0 67 0 36 0 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_6_0_0) (by decide)
theorem v6_0_0_3 : Floor4 α 6 0 0 3 52 :=
  floor4_step 6 0 0 3 52 0 0 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_2) (fun _ => v5_1_0_3) (by decide)
theorem v6_0_1_2 : Floor4 α 6 0 1 2 52 :=
  floor4_step 6 0 1 2 52 0 0 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_2) (fun _ => v6_0_1_1) (fun _ => v5_1_1_2) (by decide)
theorem v6_0_2_1 : Floor4 α 6 0 2 1 52 :=
  floor4_step 6 0 2 1 52 0 0 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_1) (fun _ => v6_0_2_0) (fun _ => v5_1_2_1) (by decide)
theorem v6_0_3_0 : Floor4 α 6 0 3 0 52 :=
  floor4_step 6 0 3 0 52 0 0 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_0) (fun _ => floor_zero _) (fun _ => v5_1_3_0) (by decide)
theorem v6_1_0_2 : Floor4 α 6 1 0 2 52 :=
  floor4_step 6 1 0 2 52 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_0_2) (fun _ => floor_zero _) (fun _ => v6_1_0_1) (fun _ => v5_2_0_2) (by decide)
theorem v6_1_1_1 : Floor4 α 6 1 1 1 52 :=
  floor4_step 6 1 1 1 52 0 27 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_1_1) (fun _ => v6_1_0_1) (fun _ => v6_1_1_0) (fun _ => v5_2_1_1) (by decide)
theorem v6_1_2_0 : Floor4 α 6 1 2 0 52 :=
  floor4_step 6 1 2 0 52 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_2_0) (fun _ => v6_1_1_0) (fun _ => floor_zero _) (fun _ => v5_2_2_0) (by decide)
theorem v6_2_0_1 : Floor4 α 6 2 0 1 52 :=
  floor4_step 6 2 0 1 52 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_0_1) (fun _ => floor_zero _) (fun _ => v6_2_0_0) (fun _ => v5_3_0_1) (by decide)
theorem v6_2_1_0 : Floor4 α 6 2 1 0 52 :=
  floor4_step 6 2 1 0 52 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_1_0) (fun _ => v6_2_0_0) (fun _ => floor_zero _) (fun _ => v5_3_1_0) (by decide)
theorem v6_3_0_0 : Floor4 α 6 3 0 0 52 :=
  floor4_step 6 3 0 0 52 0 27 0 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_4_0_0) (by decide)
theorem v7_0_0_1 : Floor4 α 7 0 0 1 48 :=
  floor4_step 7 0 0 1 48 16 0 0 32 0 (by decide)
    (fun _ => v6_0_0_1) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_0) (fun _ => floor_zero _) (by decide)
theorem v7_0_1_0 : Floor4 α 7 0 1 0 48 :=
  floor4_step 7 0 1 0 48 16 0 32 0 0 (by decide)
    (fun _ => v6_0_1_0) (fun _ => floor_zero _) (fun _ => v7_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v7_1_0_0 : Floor4 α 7 1 0 0 48 :=
  floor4_step 7 1 0 0 48 16 32 0 0 0 (by decide)
    (fun _ => v6_1_0_0) (fun _ => v7_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
