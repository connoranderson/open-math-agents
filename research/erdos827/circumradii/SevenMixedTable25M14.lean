import SevenMixedTable25M13
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_14 : Floor4 α 0 0 0 14 116 :=
  floor4_step 0 0 0 14 116 0 0 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_13 : Floor4 α 0 0 1 13 74 :=
  floor4_step 0 0 1 13 74 0 0 74 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_13) (fun _ => v0_0_1_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_12 : Floor4 α 0 0 2 12 60 :=
  floor4_step 0 0 2 12 60 0 0 45 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_12) (fun _ => v0_0_2_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_11 : Floor4 α 0 0 3 11 54 :=
  floor4_step 0 0 3 11 54 0 0 37 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_11) (fun _ => v0_0_3_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_10 : Floor4 α 0 0 4 10 51 :=
  floor4_step 0 0 4 10 51 0 0 34 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_10) (fun _ => v0_0_4_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_9 : Floor4 α 0 0 5 9 49 :=
  floor4_step 0 0 5 9 49 0 0 32 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_9) (fun _ => v0_0_5_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_8 : Floor4 α 0 0 6 8 49 :=
  floor4_step 0 0 6 8 49 0 0 31 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_8) (fun _ => v0_0_6_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_7 : Floor4 α 0 0 7 7 49 :=
  floor4_step 0 0 7 7 49 0 0 31 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_7) (fun _ => v0_0_7_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_6 : Floor4 α 0 0 8 6 49 :=
  floor4_step 0 0 8 6 49 0 0 31 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_6) (fun _ => v0_0_8_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_5 : Floor4 α 0 0 9 5 49 :=
  floor4_step 0 0 9 5 49 0 0 31 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_5) (fun _ => v0_0_9_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_4 : Floor4 α 0 0 10 4 51 :=
  floor4_step 0 0 10 4 51 0 0 32 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_4) (fun _ => v0_0_10_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_3 : Floor4 α 0 0 11 3 54 :=
  floor4_step 0 0 11 3 54 0 0 34 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_3) (fun _ => v0_0_11_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_2 : Floor4 α 0 0 12 2 60 :=
  floor4_step 0 0 12 2 60 0 0 37 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_2) (fun _ => v0_0_12_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_1 : Floor4 α 0 0 13 1 74 :=
  floor4_step 0 0 13 1 74 0 0 45 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_1) (fun _ => v0_0_13_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_0 : Floor4 α 0 0 14 0 116 :=
  floor4_step 0 0 14 0 116 0 0 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_13 : Floor4 α 0 1 0 13 116 :=
  floor4_step 0 1 0 13 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_13) (fun _ => floor_zero _) (fun _ => v0_1_0_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_12 : Floor4 α 0 1 1 12 74 :=
  floor4_step 0 1 1 12 74 0 45 74 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_12) (fun _ => v0_1_0_12) (fun _ => v0_1_1_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_11 : Floor4 α 0 1 2 11 60 :=
  floor4_step 0 1 2 11 60 0 37 45 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_11) (fun _ => v0_1_1_11) (fun _ => v0_1_2_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_10 : Floor4 α 0 1 3 10 54 :=
  floor4_step 0 1 3 10 54 0 34 37 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_10) (fun _ => v0_1_2_10) (fun _ => v0_1_3_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_9 : Floor4 α 0 1 4 9 51 :=
  floor4_step 0 1 4 9 51 0 32 34 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_9) (fun _ => v0_1_3_9) (fun _ => v0_1_4_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_8 : Floor4 α 0 1 5 8 49 :=
  floor4_step 0 1 5 8 49 0 31 32 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_8) (fun _ => v0_1_4_8) (fun _ => v0_1_5_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_7 : Floor4 α 0 1 6 7 49 :=
  floor4_step 0 1 6 7 49 0 31 31 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_7) (fun _ => v0_1_5_7) (fun _ => v0_1_6_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_6 : Floor4 α 0 1 7 6 49 :=
  floor4_step 0 1 7 6 49 0 31 31 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_6) (fun _ => v0_1_6_6) (fun _ => v0_1_7_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_5 : Floor4 α 0 1 8 5 49 :=
  floor4_step 0 1 8 5 49 0 31 31 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_5) (fun _ => v0_1_7_5) (fun _ => v0_1_8_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_4 : Floor4 α 0 1 9 4 51 :=
  floor4_step 0 1 9 4 51 0 32 32 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_4) (fun _ => v0_1_8_4) (fun _ => v0_1_9_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_3 : Floor4 α 0 1 10 3 54 :=
  floor4_step 0 1 10 3 54 0 34 34 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_3) (fun _ => v0_1_9_3) (fun _ => v0_1_10_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_2 : Floor4 α 0 1 11 2 60 :=
  floor4_step 0 1 11 2 60 0 37 37 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_2) (fun _ => v0_1_10_2) (fun _ => v0_1_11_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_1 : Floor4 α 0 1 12 1 74 :=
  floor4_step 0 1 12 1 74 0 45 45 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_1) (fun _ => v0_1_11_1) (fun _ => v0_1_12_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_0 : Floor4 α 0 1 13 0 116 :=
  floor4_step 0 1 13 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_0) (fun _ => v0_1_12_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_12 : Floor4 α 0 2 0 12 116 :=
  floor4_step 0 2 0 12 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_12) (fun _ => floor_zero _) (fun _ => v0_2_0_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_11 : Floor4 α 0 2 1 11 74 :=
  floor4_step 0 2 1 11 74 0 45 74 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_11) (fun _ => v0_2_0_11) (fun _ => v0_2_1_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_10 : Floor4 α 0 2 2 10 60 :=
  floor4_step 0 2 2 10 60 0 37 45 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_10) (fun _ => v0_2_1_10) (fun _ => v0_2_2_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_9 : Floor4 α 0 2 3 9 54 :=
  floor4_step 0 2 3 9 54 0 34 37 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_9) (fun _ => v0_2_2_9) (fun _ => v0_2_3_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_8 : Floor4 α 0 2 4 8 51 :=
  floor4_step 0 2 4 8 51 0 32 34 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_8) (fun _ => v0_2_3_8) (fun _ => v0_2_4_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_7 : Floor4 α 0 2 5 7 49 :=
  floor4_step 0 2 5 7 49 0 31 32 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_7) (fun _ => v0_2_4_7) (fun _ => v0_2_5_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_6 : Floor4 α 0 2 6 6 49 :=
  floor4_step 0 2 6 6 49 0 31 31 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_6) (fun _ => v0_2_5_6) (fun _ => v0_2_6_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_5 : Floor4 α 0 2 7 5 49 :=
  floor4_step 0 2 7 5 49 0 31 31 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_5) (fun _ => v0_2_6_5) (fun _ => v0_2_7_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_4 : Floor4 α 0 2 8 4 51 :=
  floor4_step 0 2 8 4 51 0 32 32 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_4) (fun _ => v0_2_7_4) (fun _ => v0_2_8_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_3 : Floor4 α 0 2 9 3 54 :=
  floor4_step 0 2 9 3 54 0 34 34 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_3) (fun _ => v0_2_8_3) (fun _ => v0_2_9_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_2 : Floor4 α 0 2 10 2 60 :=
  floor4_step 0 2 10 2 60 0 37 37 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_2) (fun _ => v0_2_9_2) (fun _ => v0_2_10_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_1 : Floor4 α 0 2 11 1 74 :=
  floor4_step 0 2 11 1 74 0 45 45 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_1) (fun _ => v0_2_10_1) (fun _ => v0_2_11_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_0 : Floor4 α 0 2 12 0 116 :=
  floor4_step 0 2 12 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_0) (fun _ => v0_2_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_11 : Floor4 α 0 3 0 11 116 :=
  floor4_step 0 3 0 11 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_11) (fun _ => floor_zero _) (fun _ => v0_3_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_10 : Floor4 α 0 3 1 10 74 :=
  floor4_step 0 3 1 10 74 0 45 74 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_10) (fun _ => v0_3_0_10) (fun _ => v0_3_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_9 : Floor4 α 0 3 2 9 60 :=
  floor4_step 0 3 2 9 60 0 37 45 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_9) (fun _ => v0_3_1_9) (fun _ => v0_3_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_8 : Floor4 α 0 3 3 8 54 :=
  floor4_step 0 3 3 8 54 0 34 37 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_8) (fun _ => v0_3_2_8) (fun _ => v0_3_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_7 : Floor4 α 0 3 4 7 51 :=
  floor4_step 0 3 4 7 51 0 32 34 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_7) (fun _ => v0_3_3_7) (fun _ => v0_3_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_6 : Floor4 α 0 3 5 6 49 :=
  floor4_step 0 3 5 6 49 0 31 32 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_6) (fun _ => v0_3_4_6) (fun _ => v0_3_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_5 : Floor4 α 0 3 6 5 49 :=
  floor4_step 0 3 6 5 49 0 31 31 32 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_5) (fun _ => v0_3_5_5) (fun _ => v0_3_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_4 : Floor4 α 0 3 7 4 51 :=
  floor4_step 0 3 7 4 51 0 32 32 34 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_4) (fun _ => v0_3_6_4) (fun _ => v0_3_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_3 : Floor4 α 0 3 8 3 54 :=
  floor4_step 0 3 8 3 54 0 34 34 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_3) (fun _ => v0_3_7_3) (fun _ => v0_3_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_2 : Floor4 α 0 3 9 2 60 :=
  floor4_step 0 3 9 2 60 0 37 37 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_2) (fun _ => v0_3_8_2) (fun _ => v0_3_9_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_1 : Floor4 α 0 3 10 1 74 :=
  floor4_step 0 3 10 1 74 0 45 45 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_1) (fun _ => v0_3_9_1) (fun _ => v0_3_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_11_0 : Floor4 α 0 3 11 0 116 :=
  floor4_step 0 3 11 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_11_0) (fun _ => v0_3_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_10 : Floor4 α 0 4 0 10 116 :=
  floor4_step 0 4 0 10 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_10) (fun _ => floor_zero _) (fun _ => v0_4_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_9 : Floor4 α 0 4 1 9 75 :=
  floor4_step 0 4 1 9 75 0 45 74 46 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_9) (fun _ => v0_4_0_9) (fun _ => v0_4_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_8 : Floor4 α 0 4 2 8 62 :=
  floor4_step 0 4 2 8 62 0 37 46 39 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_8) (fun _ => v0_4_1_8) (fun _ => v0_4_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_7 : Floor4 α 0 4 3 7 57 :=
  floor4_step 0 4 3 7 57 0 34 39 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_7) (fun _ => v0_4_2_7) (fun _ => v0_4_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_6 : Floor4 α 0 4 4 6 55 :=
  floor4_step 0 4 4 6 55 0 32 37 36 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_6) (fun _ => v0_4_3_6) (fun _ => v0_4_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_5 : Floor4 α 0 4 5 5 54 :=
  floor4_step 0 4 5 5 54 0 31 36 36 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_5) (fun _ => v0_4_4_5) (fun _ => v0_4_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_4 : Floor4 α 0 4 6 4 55 :=
  floor4_step 0 4 6 4 55 0 32 36 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_4) (fun _ => v0_4_5_4) (fun _ => v0_4_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_3 : Floor4 α 0 4 7 3 57 :=
  floor4_step 0 4 7 3 57 0 34 37 39 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_3) (fun _ => v0_4_6_3) (fun _ => v0_4_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_2 : Floor4 α 0 4 8 2 62 :=
  floor4_step 0 4 8 2 62 0 37 39 46 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_2) (fun _ => v0_4_7_2) (fun _ => v0_4_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_1 : Floor4 α 0 4 9 1 75 :=
  floor4_step 0 4 9 1 75 0 45 46 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_1) (fun _ => v0_4_8_1) (fun _ => v0_4_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_10_0 : Floor4 α 0 4 10 0 116 :=
  floor4_step 0 4 10 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_10_0) (fun _ => v0_4_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_9 : Floor4 α 0 5 0 9 116 :=
  floor4_step 0 5 0 9 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_9) (fun _ => floor_zero _) (fun _ => v0_5_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_8 : Floor4 α 0 5 1 8 79 :=
  floor4_step 0 5 1 8 79 0 46 74 50 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_8) (fun _ => v0_5_0_8) (fun _ => v0_5_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_7 : Floor4 α 0 5 2 7 68 :=
  floor4_step 0 5 2 7 68 0 39 50 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_7) (fun _ => v0_5_1_7) (fun _ => v0_5_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_6 : Floor4 α 0 5 3 6 65 :=
  floor4_step 0 5 3 6 65 0 37 45 44 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_6) (fun _ => v0_5_2_6) (fun _ => v0_5_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_5 : Floor4 α 0 5 4 5 65 :=
  floor4_step 0 5 4 5 65 0 36 44 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_5) (fun _ => v0_5_3_5) (fun _ => v0_5_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_4 : Floor4 α 0 5 5 4 65 :=
  floor4_step 0 5 5 4 65 0 36 45 44 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_4) (fun _ => v0_5_4_4) (fun _ => v0_5_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_3 : Floor4 α 0 5 6 3 65 :=
  floor4_step 0 5 6 3 65 0 37 44 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_3) (fun _ => v0_5_5_3) (fun _ => v0_5_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_2 : Floor4 α 0 5 7 2 68 :=
  floor4_step 0 5 7 2 68 0 39 45 50 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_2) (fun _ => v0_5_6_2) (fun _ => v0_5_7_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_1 : Floor4 α 0 5 8 1 79 :=
  floor4_step 0 5 8 1 79 0 46 50 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_1) (fun _ => v0_5_7_1) (fun _ => v0_5_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_0 : Floor4 α 0 5 9 0 116 :=
  floor4_step 0 5 9 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_0) (fun _ => v0_5_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_8 : Floor4 α 0 6 0 8 116 :=
  floor4_step 0 6 0 8 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_8) (fun _ => floor_zero _) (fun _ => v0_6_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_7 : Floor4 α 0 6 1 7 86 :=
  floor4_step 0 6 1 7 86 0 50 74 56 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_7) (fun _ => v0_6_0_7) (fun _ => v0_6_1_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_6 : Floor4 α 0 6 2 6 79 :=
  floor4_step 0 6 2 6 79 0 45 56 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_6) (fun _ => v0_6_1_6) (fun _ => v0_6_2_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_5 : Floor4 α 0 6 3 5 79 :=
  floor4_step 0 6 3 5 79 0 44 54 56 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_5) (fun _ => v0_6_2_5) (fun _ => v0_6_3_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_4 : Floor4 α 0 6 4 4 80 :=
  floor4_step 0 6 4 4 80 0 45 56 56 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_4) (fun _ => v0_6_3_4) (fun _ => v0_6_4_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_3 : Floor4 α 0 6 5 3 79 :=
  floor4_step 0 6 5 3 79 0 44 56 54 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_3) (fun _ => v0_6_4_3) (fun _ => v0_6_5_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_2 : Floor4 α 0 6 6 2 79 :=
  floor4_step 0 6 6 2 79 0 45 54 56 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_2) (fun _ => v0_6_5_2) (fun _ => v0_6_6_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_1 : Floor4 α 0 6 7 1 86 :=
  floor4_step 0 6 7 1 86 0 50 56 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_1) (fun _ => v0_6_6_1) (fun _ => v0_6_7_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_8_0 : Floor4 α 0 6 8 0 116 :=
  floor4_step 0 6 8 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_8_0) (fun _ => v0_6_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_7 : Floor4 α 0 7 0 7 116 :=
  floor4_step 0 7 0 7 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_7) (fun _ => floor_zero _) (fun _ => v0_7_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_6 : Floor4 α 0 7 1 6 94 :=
  floor4_step 0 7 1 6 94 0 56 74 63 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_6) (fun _ => v0_7_0_6) (fun _ => v0_7_1_5) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_5 : Floor4 α 0 7 2 5 92 :=
  floor4_step 0 7 2 5 92 0 54 63 64 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_5) (fun _ => v0_7_1_5) (fun _ => v0_7_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_4 : Floor4 α 0 7 3 4 95 :=
  floor4_step 0 7 3 4 95 0 56 64 66 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_4) (fun _ => v0_7_2_4) (fun _ => v0_7_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_3 : Floor4 α 0 7 4 3 95 :=
  floor4_step 0 7 4 3 95 0 56 66 64 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_3) (fun _ => v0_7_3_3) (fun _ => v0_7_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_2 : Floor4 α 0 7 5 2 92 :=
  floor4_step 0 7 5 2 92 0 54 64 63 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_2) (fun _ => v0_7_4_2) (fun _ => v0_7_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_6_1 : Floor4 α 0 7 6 1 94 :=
  floor4_step 0 7 6 1 94 0 56 63 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_6_1) (fun _ => v0_7_5_1) (fun _ => v0_7_6_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_7_0 : Floor4 α 0 7 7 0 116 :=
  floor4_step 0 7 7 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_7_0) (fun _ => v0_7_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_6 : Floor4 α 0 8 0 6 116 :=
  floor4_step 0 8 0 6 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_6) (fun _ => floor_zero _) (fun _ => v0_8_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_5 : Floor4 α 0 8 1 5 102 :=
  floor4_step 0 8 1 5 102 0 63 74 68 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_5) (fun _ => v0_8_0_5) (fun _ => v0_8_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_4 : Floor4 α 0 8 2 4 104 :=
  floor4_step 0 8 2 4 104 0 64 68 71 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_4) (fun _ => v0_8_1_4) (fun _ => v0_8_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_3 : Floor4 α 0 8 3 3 106 :=
  floor4_step 0 8 3 3 106 0 66 71 71 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_3) (fun _ => v0_8_2_3) (fun _ => v0_8_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_2 : Floor4 α 0 8 4 2 104 :=
  floor4_step 0 8 4 2 104 0 64 71 68 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_2) (fun _ => v0_8_3_2) (fun _ => v0_8_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_5_1 : Floor4 α 0 8 5 1 102 :=
  floor4_step 0 8 5 1 102 0 63 68 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_5_1) (fun _ => v0_8_4_1) (fun _ => v0_8_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_6_0 : Floor4 α 0 8 6 0 116 :=
  floor4_step 0 8 6 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_6_0) (fun _ => v0_8_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_5 : Floor4 α 0 9 0 5 116 :=
  floor4_step 0 9 0 5 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_5) (fun _ => floor_zero _) (fun _ => v0_9_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_4 : Floor4 α 0 9 1 4 109 :=
  floor4_step 0 9 1 4 109 0 68 74 72 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_4) (fun _ => v0_9_0_4) (fun _ => v0_9_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_9_2_3 : Floor4 α 0 9 2 3 112 :=
  floor4_step 0 9 2 3 112 0 71 72 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_2_3) (fun _ => v0_9_1_3) (fun _ => v0_9_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_9_3_2 : Floor4 α 0 9 3 2 112 :=
  floor4_step 0 9 3 2 112 0 71 74 72 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_3_2) (fun _ => v0_9_2_2) (fun _ => v0_9_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_9_4_1 : Floor4 α 0 9 4 1 109 :=
  floor4_step 0 9 4 1 109 0 68 72 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_4_1) (fun _ => v0_9_3_1) (fun _ => v0_9_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_5_0 : Floor4 α 0 9 5 0 116 :=
  floor4_step 0 9 5 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_5_0) (fun _ => v0_9_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_10_0_4 : Floor4 α 0 10 0 4 116 :=
  floor4_step 0 10 0 4 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_4) (fun _ => floor_zero _) (fun _ => v0_10_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_10_1_3 : Floor4 α 0 10 1 3 113 :=
  floor4_step 0 10 1 3 113 0 72 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_1_3) (fun _ => v0_10_0_3) (fun _ => v0_10_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_10_2_2 : Floor4 α 0 10 2 2 116 :=
  floor4_step 0 10 2 2 116 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_2_2) (fun _ => v0_10_1_2) (fun _ => v0_10_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_10_3_1 : Floor4 α 0 10 3 1 113 :=
  floor4_step 0 10 3 1 113 0 72 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_3_1) (fun _ => v0_10_2_1) (fun _ => v0_10_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_10_4_0 : Floor4 α 0 10 4 0 116 :=
  floor4_step 0 10 4 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_4_0) (fun _ => v0_10_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_11_0_3 : Floor4 α 0 11 0 3 116 :=
  floor4_step 0 11 0 3 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_0_3) (fun _ => floor_zero _) (fun _ => v0_11_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_11_1_2 : Floor4 α 0 11 1 2 116 :=
  floor4_step 0 11 1 2 116 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_1_2) (fun _ => v0_11_0_2) (fun _ => v0_11_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_11_2_1 : Floor4 α 0 11 2 1 116 :=
  floor4_step 0 11 2 1 116 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_2_1) (fun _ => v0_11_1_1) (fun _ => v0_11_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_11_3_0 : Floor4 α 0 11 3 0 116 :=
  floor4_step 0 11 3 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_3_0) (fun _ => v0_11_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_12 : Floor4 α 1 0 0 12 98 :=
  floor4_step 1 0 0 12 98 45 0 0 61 0 (by decide)
    (fun _ => v0_0_0_12) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_11) (fun _ => floor_zero _) (by decide)
theorem v1_0_1_11 : Floor4 α 1 0 1 11 61 :=
  floor4_step 1 0 1 11 61 26 0 61 36 0 (by decide)
    (fun _ => v0_0_1_11) (fun _ => floor_zero _) (fun _ => v1_0_0_11) (fun _ => v1_0_1_10) (fun _ => floor_zero _) (by decide)
theorem v1_0_2_10 : Floor4 α 1 0 2 10 48 :=
  floor4_step 1 0 2 10 48 0 0 36 28 37 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_10) (fun _ => v1_0_2_9) (fun _ => v0_1_2_10) (by decide)
theorem v1_0_3_9 : Floor4 α 1 0 3 9 42 :=
  floor4_step 1 0 3 9 42 20 0 28 25 0 (by decide)
    (fun _ => v0_0_3_9) (fun _ => floor_zero _) (fun _ => v1_0_2_9) (fun _ => v1_0_3_8) (fun _ => floor_zero _) (by decide)
theorem v1_0_4_8 : Floor4 α 1 0 4 8 40 :=
  floor4_step 1 0 4 8 40 0 0 25 24 32 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_8) (fun _ => v1_0_4_7) (fun _ => v0_1_4_8) (by decide)
theorem v1_0_5_7 : Floor4 α 1 0 5 7 39 :=
  floor4_step 1 0 5 7 39 19 0 24 24 0 (by decide)
    (fun _ => v0_0_5_7) (fun _ => floor_zero _) (fun _ => v1_0_4_7) (fun _ => v1_0_5_6) (fun _ => floor_zero _) (by decide)
theorem v1_0_6_6 : Floor4 α 1 0 6 6 39 :=
  floor4_step 1 0 6 6 39 19 0 24 24 0 (by decide)
    (fun _ => v0_0_6_6) (fun _ => floor_zero _) (fun _ => v1_0_5_6) (fun _ => v1_0_6_5) (fun _ => floor_zero _) (by decide)
theorem v1_0_7_5 : Floor4 α 1 0 7 5 39 :=
  floor4_step 1 0 7 5 39 19 0 24 24 0 (by decide)
    (fun _ => v0_0_7_5) (fun _ => floor_zero _) (fun _ => v1_0_6_5) (fun _ => v1_0_7_4) (fun _ => floor_zero _) (by decide)
theorem v1_0_8_4 : Floor4 α 1 0 8 4 40 :=
  floor4_step 1 0 8 4 40 0 0 24 25 32 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_4) (fun _ => v1_0_8_3) (fun _ => v0_1_8_4) (by decide)
theorem v1_0_9_3 : Floor4 α 1 0 9 3 42 :=
  floor4_step 1 0 9 3 42 20 0 25 28 0 (by decide)
    (fun _ => v0_0_9_3) (fun _ => floor_zero _) (fun _ => v1_0_8_3) (fun _ => v1_0_9_2) (fun _ => floor_zero _) (by decide)
theorem v1_0_10_2 : Floor4 α 1 0 10 2 48 :=
  floor4_step 1 0 10 2 48 0 0 28 36 37 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_2) (fun _ => v1_0_10_1) (fun _ => v0_1_10_2) (by decide)
theorem v1_0_11_1 : Floor4 α 1 0 11 1 61 :=
  floor4_step 1 0 11 1 61 26 0 36 61 0 (by decide)
    (fun _ => v0_0_11_1) (fun _ => floor_zero _) (fun _ => v1_0_10_1) (fun _ => v1_0_11_0) (fun _ => floor_zero _) (by decide)
theorem v1_0_12_0 : Floor4 α 1 0 12 0 98 :=
  floor4_step 1 0 12 0 98 45 0 61 0 0 (by decide)
    (fun _ => v0_0_12_0) (fun _ => floor_zero _) (fun _ => v1_0_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_1_0_11 : Floor4 α 1 1 0 11 98 :=
  floor4_step 1 1 0 11 98 45 61 0 61 0 (by decide)
    (fun _ => v0_1_0_11) (fun _ => v1_0_0_11) (fun _ => floor_zero _) (fun _ => v1_1_0_10) (fun _ => floor_zero _) (by decide)
theorem v1_1_1_10 : Floor4 α 1 1 1 10 61 :=
  floor4_step 1 1 1 10 61 26 36 61 36 0 (by decide)
    (fun _ => v0_1_1_10) (fun _ => v1_0_1_10) (fun _ => v1_1_0_10) (fun _ => v1_1_1_9) (fun _ => floor_zero _) (by decide)
theorem v1_1_2_9 : Floor4 α 1 1 2 9 48 :=
  floor4_step 1 1 2 9 48 0 28 36 28 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_9) (fun _ => v1_1_1_9) (fun _ => v1_1_2_8) (fun _ => v0_2_2_9) (by decide)
theorem v1_1_3_8 : Floor4 α 1 1 3 8 42 :=
  floor4_step 1 1 3 8 42 20 25 28 25 0 (by decide)
    (fun _ => v0_1_3_8) (fun _ => v1_0_3_8) (fun _ => v1_1_2_8) (fun _ => v1_1_3_7) (fun _ => floor_zero _) (by decide)
theorem v1_1_4_7 : Floor4 α 1 1 4 7 40 :=
  floor4_step 1 1 4 7 40 0 24 25 24 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_7) (fun _ => v1_1_3_7) (fun _ => v1_1_4_6) (fun _ => v0_2_4_7) (by decide)
theorem v1_1_5_6 : Floor4 α 1 1 5 6 39 :=
  floor4_step 1 1 5 6 39 19 24 24 24 0 (by decide)
    (fun _ => v0_1_5_6) (fun _ => v1_0_5_6) (fun _ => v1_1_4_6) (fun _ => v1_1_5_5) (fun _ => floor_zero _) (by decide)
theorem v1_1_6_5 : Floor4 α 1 1 6 5 39 :=
  floor4_step 1 1 6 5 39 19 24 24 24 0 (by decide)
    (fun _ => v0_1_6_5) (fun _ => v1_0_6_5) (fun _ => v1_1_5_5) (fun _ => v1_1_6_4) (fun _ => floor_zero _) (by decide)
theorem v1_1_7_4 : Floor4 α 1 1 7 4 40 :=
  floor4_step 1 1 7 4 40 0 24 24 25 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_4) (fun _ => v1_1_6_4) (fun _ => v1_1_7_3) (fun _ => v0_2_7_4) (by decide)
theorem v1_1_8_3 : Floor4 α 1 1 8 3 42 :=
  floor4_step 1 1 8 3 42 20 25 25 28 0 (by decide)
    (fun _ => v0_1_8_3) (fun _ => v1_0_8_3) (fun _ => v1_1_7_3) (fun _ => v1_1_8_2) (fun _ => floor_zero _) (by decide)
theorem v1_1_9_2 : Floor4 α 1 1 9 2 48 :=
  floor4_step 1 1 9 2 48 0 28 28 36 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_2) (fun _ => v1_1_8_2) (fun _ => v1_1_9_1) (fun _ => v0_2_9_2) (by decide)
theorem v1_1_10_1 : Floor4 α 1 1 10 1 61 :=
  floor4_step 1 1 10 1 61 26 36 36 61 0 (by decide)
    (fun _ => v0_1_10_1) (fun _ => v1_0_10_1) (fun _ => v1_1_9_1) (fun _ => v1_1_10_0) (fun _ => floor_zero _) (by decide)
theorem v1_1_11_0 : Floor4 α 1 1 11 0 98 :=
  floor4_step 1 1 11 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_1_11_0) (fun _ => v1_0_11_0) (fun _ => v1_1_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_2_0_10 : Floor4 α 1 2 0 10 98 :=
  floor4_step 1 2 0 10 98 45 61 0 61 0 (by decide)
    (fun _ => v0_2_0_10) (fun _ => v1_1_0_10) (fun _ => floor_zero _) (fun _ => v1_2_0_9) (fun _ => floor_zero _) (by decide)
theorem v1_2_1_9 : Floor4 α 1 2 1 9 61 :=
  floor4_step 1 2 1 9 61 26 36 61 36 0 (by decide)
    (fun _ => v0_2_1_9) (fun _ => v1_1_1_9) (fun _ => v1_2_0_9) (fun _ => v1_2_1_8) (fun _ => floor_zero _) (by decide)
theorem v1_2_2_8 : Floor4 α 1 2 2 8 49 :=
  floor4_step 1 2 2 8 49 0 28 36 29 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_8) (fun _ => v1_2_1_8) (fun _ => v1_2_2_7) (fun _ => v0_3_2_8) (by decide)
theorem v1_2_3_7 : Floor4 α 1 2 3 7 43 :=
  floor4_step 1 2 3 7 43 20 25 29 26 0 (by decide)
    (fun _ => v0_2_3_7) (fun _ => v1_1_3_7) (fun _ => v1_2_2_7) (fun _ => v1_2_3_6) (fun _ => floor_zero _) (by decide)
theorem v1_2_4_6 : Floor4 α 1 2 4 6 42 :=
  floor4_step 1 2 4 6 42 0 24 26 26 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_6) (fun _ => v1_2_3_6) (fun _ => v1_2_4_5) (fun _ => v0_3_4_6) (by decide)
theorem v1_2_5_5 : Floor4 α 1 2 5 5 42 :=
  floor4_step 1 2 5 5 42 0 24 26 26 31 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_5) (fun _ => v1_2_4_5) (fun _ => v1_2_5_4) (fun _ => v0_3_5_5) (by decide)
theorem v1_2_6_4 : Floor4 α 1 2 6 4 42 :=
  floor4_step 1 2 6 4 42 0 24 26 26 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_4) (fun _ => v1_2_5_4) (fun _ => v1_2_6_3) (fun _ => v0_3_6_4) (by decide)
theorem v1_2_7_3 : Floor4 α 1 2 7 3 43 :=
  floor4_step 1 2 7 3 43 20 25 26 29 0 (by decide)
    (fun _ => v0_2_7_3) (fun _ => v1_1_7_3) (fun _ => v1_2_6_3) (fun _ => v1_2_7_2) (fun _ => floor_zero _) (by decide)
theorem v1_2_8_2 : Floor4 α 1 2 8 2 49 :=
  floor4_step 1 2 8 2 49 0 28 29 36 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_8_2) (fun _ => v1_2_7_2) (fun _ => v1_2_8_1) (fun _ => v0_3_8_2) (by decide)
theorem v1_2_9_1 : Floor4 α 1 2 9 1 61 :=
  floor4_step 1 2 9 1 61 26 36 36 61 0 (by decide)
    (fun _ => v0_2_9_1) (fun _ => v1_1_9_1) (fun _ => v1_2_8_1) (fun _ => v1_2_9_0) (fun _ => floor_zero _) (by decide)
theorem v1_2_10_0 : Floor4 α 1 2 10 0 98 :=
  floor4_step 1 2 10 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_2_10_0) (fun _ => v1_1_10_0) (fun _ => v1_2_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_3_0_9 : Floor4 α 1 3 0 9 98 :=
  floor4_step 1 3 0 9 98 45 61 0 61 0 (by decide)
    (fun _ => v0_3_0_9) (fun _ => v1_2_0_9) (fun _ => floor_zero _) (fun _ => v1_3_0_8) (fun _ => floor_zero _) (by decide)
theorem v1_3_1_8 : Floor4 α 1 3 1 8 63 :=
  floor4_step 1 3 1 8 63 26 36 61 38 0 (by decide)
    (fun _ => v0_3_1_8) (fun _ => v1_2_1_8) (fun _ => v1_3_0_8) (fun _ => v1_3_1_7) (fun _ => floor_zero _) (by decide)
theorem v1_3_2_7 : Floor4 α 1 3 2 7 52 :=
  floor4_step 1 3 2 7 52 22 29 38 32 0 (by decide)
    (fun _ => v0_3_2_7) (fun _ => v1_2_2_7) (fun _ => v1_3_1_7) (fun _ => v1_3_2_6) (fun _ => floor_zero _) (by decide)
theorem v1_3_3_6 : Floor4 α 1 3 3 6 49 :=
  floor4_step 1 3 3 6 49 0 26 32 31 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_6) (fun _ => v1_3_2_6) (fun _ => v1_3_3_5) (fun _ => v0_4_3_6) (by decide)
theorem v1_3_4_5 : Floor4 α 1 3 4 5 48 :=
  floor4_step 1 3 4 5 48 0 26 31 31 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_4_5) (fun _ => v1_3_3_5) (fun _ => v1_3_4_4) (fun _ => v0_4_4_5) (by decide)
theorem v1_3_5_4 : Floor4 α 1 3 5 4 48 :=
  floor4_step 1 3 5 4 48 0 26 31 31 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_4) (fun _ => v1_3_4_4) (fun _ => v1_3_5_3) (fun _ => v0_4_5_4) (by decide)
theorem v1_3_6_3 : Floor4 α 1 3 6 3 49 :=
  floor4_step 1 3 6 3 49 0 26 31 32 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_6_3) (fun _ => v1_3_5_3) (fun _ => v1_3_6_2) (fun _ => v0_4_6_3) (by decide)
theorem v1_3_7_2 : Floor4 α 1 3 7 2 52 :=
  floor4_step 1 3 7 2 52 22 29 32 38 0 (by decide)
    (fun _ => v0_3_7_2) (fun _ => v1_2_7_2) (fun _ => v1_3_6_2) (fun _ => v1_3_7_1) (fun _ => floor_zero _) (by decide)
theorem v1_3_8_1 : Floor4 α 1 3 8 1 63 :=
  floor4_step 1 3 8 1 63 26 36 38 61 0 (by decide)
    (fun _ => v0_3_8_1) (fun _ => v1_2_8_1) (fun _ => v1_3_7_1) (fun _ => v1_3_8_0) (fun _ => floor_zero _) (by decide)
theorem v1_3_9_0 : Floor4 α 1 3 9 0 98 :=
  floor4_step 1 3 9 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_3_9_0) (fun _ => v1_2_9_0) (fun _ => v1_3_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_4_0_8 : Floor4 α 1 4 0 8 98 :=
  floor4_step 1 4 0 8 98 45 61 0 61 0 (by decide)
    (fun _ => v0_4_0_8) (fun _ => v1_3_0_8) (fun _ => floor_zero _) (fun _ => v1_4_0_7) (fun _ => floor_zero _) (by decide)
theorem v1_4_1_7 : Floor4 α 1 4 1 7 68 :=
  floor4_step 1 4 1 7 68 0 38 61 42 50 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_7) (fun _ => v1_4_0_7) (fun _ => v1_4_1_6) (fun _ => v0_5_1_7) (by decide)
theorem v1_4_2_6 : Floor4 α 1 4 2 6 61 :=
  floor4_step 1 4 2 6 61 0 32 42 40 45 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_6) (fun _ => v1_4_1_6) (fun _ => v1_4_2_5) (fun _ => v0_5_2_6) (by decide)
theorem v1_4_3_5 : Floor4 α 1 4 3 5 60 :=
  floor4_step 1 4 3 5 60 0 31 40 41 44 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_5) (fun _ => v1_4_2_5) (fun _ => v1_4_3_4) (fun _ => v0_5_3_5) (by decide)
theorem v1_4_4_4 : Floor4 α 1 4 4 4 61 :=
  floor4_step 1 4 4 4 61 0 31 41 41 45 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_4) (fun _ => v1_4_3_4) (fun _ => v1_4_4_3) (fun _ => v0_5_4_4) (by decide)
theorem v1_4_5_3 : Floor4 α 1 4 5 3 60 :=
  floor4_step 1 4 5 3 60 0 31 41 40 44 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_3) (fun _ => v1_4_4_3) (fun _ => v1_4_5_2) (fun _ => v0_5_5_3) (by decide)
theorem v1_4_6_2 : Floor4 α 1 4 6 2 61 :=
  floor4_step 1 4 6 2 61 0 32 40 42 45 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_6_2) (fun _ => v1_4_5_2) (fun _ => v1_4_6_1) (fun _ => v0_5_6_2) (by decide)
theorem v1_4_7_1 : Floor4 α 1 4 7 1 68 :=
  floor4_step 1 4 7 1 68 0 38 42 61 50 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_7_1) (fun _ => v1_4_6_1) (fun _ => v1_4_7_0) (fun _ => v0_5_7_1) (by decide)
theorem v1_4_8_0 : Floor4 α 1 4 8 0 98 :=
  floor4_step 1 4 8 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_4_8_0) (fun _ => v1_3_8_0) (fun _ => v1_4_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_7 : Floor4 α 1 5 0 7 98 :=
  floor4_step 1 5 0 7 98 45 61 0 61 0 (by decide)
    (fun _ => v0_5_0_7) (fun _ => v1_4_0_7) (fun _ => floor_zero _) (fun _ => v1_5_0_6) (fun _ => floor_zero _) (by decide)
theorem v1_5_1_6 : Floor4 α 1 5 1 6 75 :=
  floor4_step 1 5 1 6 75 0 42 61 48 56 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_6) (fun _ => v1_5_0_6) (fun _ => v1_5_1_5) (fun _ => v0_6_1_6) (by decide)
theorem v1_5_2_5 : Floor4 α 1 5 2 5 73 :=
  floor4_step 1 5 2 5 73 0 40 48 50 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_5) (fun _ => v1_5_1_5) (fun _ => v1_5_2_4) (fun _ => v0_6_2_5) (by decide)
theorem v1_5_3_4 : Floor4 α 1 5 3 4 75 :=
  floor4_step 1 5 3 4 75 30 41 50 52 0 (by decide)
    (fun _ => v0_5_3_4) (fun _ => v1_4_3_4) (fun _ => v1_5_2_4) (fun _ => v1_5_3_3) (fun _ => floor_zero _) (by decide)
theorem v1_5_4_3 : Floor4 α 1 5 4 3 75 :=
  floor4_step 1 5 4 3 75 30 41 52 50 0 (by decide)
    (fun _ => v0_5_4_3) (fun _ => v1_4_4_3) (fun _ => v1_5_3_3) (fun _ => v1_5_4_2) (fun _ => floor_zero _) (by decide)
theorem v1_5_5_2 : Floor4 α 1 5 5 2 73 :=
  floor4_step 1 5 5 2 73 0 40 50 48 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_2) (fun _ => v1_5_4_2) (fun _ => v1_5_5_1) (fun _ => v0_6_5_2) (by decide)
theorem v1_5_6_1 : Floor4 α 1 5 6 1 75 :=
  floor4_step 1 5 6 1 75 0 42 48 61 56 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_1) (fun _ => v1_5_5_1) (fun _ => v1_5_6_0) (fun _ => v0_6_6_1) (by decide)
theorem v1_5_7_0 : Floor4 α 1 5 7 0 98 :=
  floor4_step 1 5 7 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_5_7_0) (fun _ => v1_4_7_0) (fun _ => v1_5_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_6_0_6 : Floor4 α 1 6 0 6 98 :=
  floor4_step 1 6 0 6 98 45 61 0 61 0 (by decide)
    (fun _ => v0_6_0_6) (fun _ => v1_5_0_6) (fun _ => floor_zero _) (fun _ => v1_6_0_5) (fun _ => floor_zero _) (by decide)
theorem v1_6_1_5 : Floor4 α 1 6 1 5 83 :=
  floor4_step 1 6 1 5 83 0 48 61 54 63 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_5) (fun _ => v1_6_0_5) (fun _ => v1_6_1_4) (fun _ => v0_7_1_5) (by decide)
theorem v1_6_2_4 : Floor4 α 1 6 2 4 86 :=
  floor4_step 1 6 2 4 86 0 50 54 58 64 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_4) (fun _ => v1_6_1_4) (fun _ => v1_6_2_3) (fun _ => v0_7_2_4) (by decide)
theorem v1_6_3_3 : Floor4 α 1 6 3 3 88 :=
  floor4_step 1 6 3 3 88 38 52 58 58 0 (by decide)
    (fun _ => v0_6_3_3) (fun _ => v1_5_3_3) (fun _ => v1_6_2_3) (fun _ => v1_6_3_2) (fun _ => floor_zero _) (by decide)
theorem v1_6_4_2 : Floor4 α 1 6 4 2 86 :=
  floor4_step 1 6 4 2 86 0 50 58 54 64 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_4_2) (fun _ => v1_6_3_2) (fun _ => v1_6_4_1) (fun _ => v0_7_4_2) (by decide)
theorem v1_6_5_1 : Floor4 α 1 6 5 1 83 :=
  floor4_step 1 6 5 1 83 0 48 54 61 63 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_5_1) (fun _ => v1_6_4_1) (fun _ => v1_6_5_0) (fun _ => v0_7_5_1) (by decide)
theorem v1_6_6_0 : Floor4 α 1 6 6 0 98 :=
  floor4_step 1 6 6 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_6_6_0) (fun _ => v1_5_6_0) (fun _ => v1_6_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_7_0_5 : Floor4 α 1 7 0 5 98 :=
  floor4_step 1 7 0 5 98 45 61 0 61 0 (by decide)
    (fun _ => v0_7_0_5) (fun _ => v1_6_0_5) (fun _ => floor_zero _) (fun _ => v1_7_0_4) (fun _ => floor_zero _) (by decide)
theorem v1_7_1_4 : Floor4 α 1 7 1 4 91 :=
  floor4_step 1 7 1 4 91 0 54 61 59 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_1_4) (fun _ => v1_7_0_4) (fun _ => v1_7_1_3) (fun _ => v0_8_1_4) (by decide)
theorem v1_7_2_3 : Floor4 α 1 7 2 3 95 :=
  floor4_step 1 7 2 3 95 0 58 59 61 71 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_2_3) (fun _ => v1_7_1_3) (fun _ => v1_7_2_2) (fun _ => v0_8_2_3) (by decide)
theorem v1_7_3_2 : Floor4 α 1 7 3 2 95 :=
  floor4_step 1 7 3 2 95 0 58 61 59 71 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_3_2) (fun _ => v1_7_2_2) (fun _ => v1_7_3_1) (fun _ => v0_8_3_2) (by decide)
theorem v1_7_4_1 : Floor4 α 1 7 4 1 91 :=
  floor4_step 1 7 4 1 91 0 54 59 61 68 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_4_1) (fun _ => v1_7_3_1) (fun _ => v1_7_4_0) (fun _ => v0_8_4_1) (by decide)
theorem v1_7_5_0 : Floor4 α 1 7 5 0 98 :=
  floor4_step 1 7 5 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_7_5_0) (fun _ => v1_6_5_0) (fun _ => v1_7_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_8_0_4 : Floor4 α 1 8 0 4 98 :=
  floor4_step 1 8 0 4 98 45 61 0 61 0 (by decide)
    (fun _ => v0_8_0_4) (fun _ => v1_7_0_4) (fun _ => floor_zero _) (fun _ => v1_8_0_3) (fun _ => floor_zero _) (by decide)
theorem v1_8_1_3 : Floor4 α 1 8 1 3 96 :=
  floor4_step 1 8 1 3 96 0 59 61 61 72 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_1_3) (fun _ => v1_8_0_3) (fun _ => v1_8_1_2) (fun _ => v0_9_1_3) (by decide)
theorem v1_8_2_2 : Floor4 α 1 8 2 2 98 :=
  floor4_step 1 8 2 2 98 45 61 61 61 0 (by decide)
    (fun _ => v0_8_2_2) (fun _ => v1_7_2_2) (fun _ => v1_8_1_2) (fun _ => v1_8_2_1) (fun _ => floor_zero _) (by decide)
theorem v1_8_3_1 : Floor4 α 1 8 3 1 96 :=
  floor4_step 1 8 3 1 96 0 59 61 61 72 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_3_1) (fun _ => v1_8_2_1) (fun _ => v1_8_3_0) (fun _ => v0_9_3_1) (by decide)
theorem v1_8_4_0 : Floor4 α 1 8 4 0 98 :=
  floor4_step 1 8 4 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_8_4_0) (fun _ => v1_7_4_0) (fun _ => v1_8_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_9_0_3 : Floor4 α 1 9 0 3 98 :=
  floor4_step 1 9 0 3 98 45 61 0 61 0 (by decide)
    (fun _ => v0_9_0_3) (fun _ => v1_8_0_3) (fun _ => floor_zero _) (fun _ => v1_9_0_2) (fun _ => floor_zero _) (by decide)
theorem v1_9_1_2 : Floor4 α 1 9 1 2 98 :=
  floor4_step 1 9 1 2 98 45 61 61 61 0 (by decide)
    (fun _ => v0_9_1_2) (fun _ => v1_8_1_2) (fun _ => v1_9_0_2) (fun _ => v1_9_1_1) (fun _ => floor_zero _) (by decide)
theorem v1_9_2_1 : Floor4 α 1 9 2 1 98 :=
  floor4_step 1 9 2 1 98 45 61 61 61 0 (by decide)
    (fun _ => v0_9_2_1) (fun _ => v1_8_2_1) (fun _ => v1_9_1_1) (fun _ => v1_9_2_0) (fun _ => floor_zero _) (by decide)
theorem v1_9_3_0 : Floor4 α 1 9 3 0 98 :=
  floor4_step 1 9 3 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_9_3_0) (fun _ => v1_8_3_0) (fun _ => v1_9_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_10_0_2 : Floor4 α 1 10 0 2 98 :=
  floor4_step 1 10 0 2 98 45 61 0 61 0 (by decide)
    (fun _ => v0_10_0_2) (fun _ => v1_9_0_2) (fun _ => floor_zero _) (fun _ => v1_10_0_1) (fun _ => floor_zero _) (by decide)
theorem v1_10_1_1 : Floor4 α 1 10 1 1 98 :=
  floor4_step 1 10 1 1 98 45 61 61 61 0 (by decide)
    (fun _ => v0_10_1_1) (fun _ => v1_9_1_1) (fun _ => v1_10_0_1) (fun _ => v1_10_1_0) (fun _ => floor_zero _) (by decide)
theorem v1_10_2_0 : Floor4 α 1 10 2 0 98 :=
  floor4_step 1 10 2 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_10_2_0) (fun _ => v1_9_2_0) (fun _ => v1_10_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_11_0_1 : Floor4 α 1 11 0 1 98 :=
  floor4_step 1 11 0 1 98 45 61 0 61 0 (by decide)
    (fun _ => v0_11_0_1) (fun _ => v1_10_0_1) (fun _ => floor_zero _) (fun _ => v1_11_0_0) (fun _ => floor_zero _) (by decide)
theorem v1_11_1_0 : Floor4 α 1 11 1 0 98 :=
  floor4_step 1 11 1 0 98 45 61 61 0 0 (by decide)
    (fun _ => v0_11_1_0) (fun _ => v1_10_1_0) (fun _ => v1_11_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_0_0_10 : Floor4 α 2 0 0 10 82 :=
  floor4_step 2 0 0 10 82 0 0 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_9) (fun _ => v1_1_0_10) (by decide)
theorem v2_0_1_9 : Floor4 α 2 0 1 9 49 :=
  floor4_step 2 0 1 9 49 0 0 49 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_9) (fun _ => v2_0_1_8) (fun _ => v1_1_1_9) (by decide)
theorem v2_0_2_8 : Floor4 α 2 0 2 8 36 :=
  floor4_step 2 0 2 8 36 0 0 27 19 28 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_8) (fun _ => v2_0_2_7) (fun _ => v1_1_2_8) (by decide)
theorem v2_0_3_7 : Floor4 α 2 0 3 7 32 :=
  floor4_step 2 0 3 7 32 0 0 19 18 25 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_7) (fun _ => v2_0_3_6) (fun _ => v1_1_3_7) (by decide)
theorem v2_0_4_6 : Floor4 α 2 0 4 6 31 :=
  floor4_step 2 0 4 6 31 0 0 18 18 24 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_6) (fun _ => v2_0_4_5) (fun _ => v1_1_4_6) (by decide)
theorem v2_0_5_5 : Floor4 α 2 0 5 5 31 :=
  floor4_step 2 0 5 5 31 0 0 18 18 24 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_5) (fun _ => v2_0_5_4) (fun _ => v1_1_5_5) (by decide)
theorem v2_0_6_4 : Floor4 α 2 0 6 4 31 :=
  floor4_step 2 0 6 4 31 0 0 18 18 24 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_4) (fun _ => v2_0_6_3) (fun _ => v1_1_6_4) (by decide)
theorem v2_0_7_3 : Floor4 α 2 0 7 3 32 :=
  floor4_step 2 0 7 3 32 0 0 18 19 25 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_3) (fun _ => v2_0_7_2) (fun _ => v1_1_7_3) (by decide)
theorem v2_0_8_2 : Floor4 α 2 0 8 2 36 :=
  floor4_step 2 0 8 2 36 0 0 19 27 28 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_2) (fun _ => v2_0_8_1) (fun _ => v1_1_8_2) (by decide)
theorem v2_0_9_1 : Floor4 α 2 0 9 1 49 :=
  floor4_step 2 0 9 1 49 0 0 27 49 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_1) (fun _ => v2_0_9_0) (fun _ => v1_1_9_1) (by decide)
theorem v2_0_10_0 : Floor4 α 2 0 10 0 82 :=
  floor4_step 2 0 10 0 82 0 0 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_0) (fun _ => floor_zero _) (fun _ => v1_1_10_0) (by decide)
theorem v2_1_0_9 : Floor4 α 2 1 0 9 82 :=
  floor4_step 2 1 0 9 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_9) (fun _ => floor_zero _) (fun _ => v2_1_0_8) (fun _ => v1_2_0_9) (by decide)
theorem v2_1_1_8 : Floor4 α 2 1 1 8 49 :=
  floor4_step 2 1 1 8 49 0 27 49 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_8) (fun _ => v2_1_0_8) (fun _ => v2_1_1_7) (fun _ => v1_2_1_8) (by decide)
theorem v2_1_2_7 : Floor4 α 2 1 2 7 38 :=
  floor4_step 2 1 2 7 38 0 19 27 21 29 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_7) (fun _ => v2_1_1_7) (fun _ => v2_1_2_6) (fun _ => v1_2_2_7) (by decide)
theorem v2_1_3_6 : Floor4 α 2 1 3 6 35 :=
  floor4_step 2 1 3 6 35 0 18 21 21 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_6) (fun _ => v2_1_2_6) (fun _ => v2_1_3_5) (fun _ => v1_2_3_6) (by decide)
theorem v2_1_4_5 : Floor4 α 2 1 4 5 35 :=
  floor4_step 2 1 4 5 35 0 18 21 21 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_5) (fun _ => v2_1_3_5) (fun _ => v2_1_4_4) (fun _ => v1_2_4_5) (by decide)
theorem v2_1_5_4 : Floor4 α 2 1 5 4 35 :=
  floor4_step 2 1 5 4 35 0 18 21 21 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_4) (fun _ => v2_1_4_4) (fun _ => v2_1_5_3) (fun _ => v1_2_5_4) (by decide)
theorem v2_1_6_3 : Floor4 α 2 1 6 3 35 :=
  floor4_step 2 1 6 3 35 0 18 21 21 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_3) (fun _ => v2_1_5_3) (fun _ => v2_1_6_2) (fun _ => v1_2_6_3) (by decide)
theorem v2_1_7_2 : Floor4 α 2 1 7 2 38 :=
  floor4_step 2 1 7 2 38 0 19 21 27 29 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_2) (fun _ => v2_1_6_2) (fun _ => v2_1_7_1) (fun _ => v1_2_7_2) (by decide)
theorem v2_1_8_1 : Floor4 α 2 1 8 1 49 :=
  floor4_step 2 1 8 1 49 0 27 27 49 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_1) (fun _ => v2_1_7_1) (fun _ => v2_1_8_0) (fun _ => v1_2_8_1) (by decide)
theorem v2_1_9_0 : Floor4 α 2 1 9 0 82 :=
  floor4_step 2 1 9 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_0) (fun _ => v2_1_8_0) (fun _ => floor_zero _) (fun _ => v1_2_9_0) (by decide)
theorem v2_2_0_8 : Floor4 α 2 2 0 8 82 :=
  floor4_step 2 2 0 8 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_8) (fun _ => floor_zero _) (fun _ => v2_2_0_7) (fun _ => v1_3_0_8) (by decide)
theorem v2_2_1_7 : Floor4 α 2 2 1 7 51 :=
  floor4_step 2 2 1 7 51 0 27 49 29 38 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_7) (fun _ => v2_2_0_7) (fun _ => v2_2_1_6) (fun _ => v1_3_1_7) (by decide)
theorem v2_2_2_6 : Floor4 α 2 2 2 6 43 :=
  floor4_step 2 2 2 6 43 0 21 29 26 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_6) (fun _ => v2_2_1_6) (fun _ => v2_2_2_5) (fun _ => v1_3_2_6) (by decide)
theorem v2_2_3_5 : Floor4 α 2 2 3 5 43 :=
  floor4_step 2 2 3 5 43 0 21 26 28 31 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_5) (fun _ => v2_2_2_5) (fun _ => v2_2_3_4) (fun _ => v1_3_3_5) (by decide)
theorem v2_2_4_4 : Floor4 α 2 2 4 4 44 :=
  floor4_step 2 2 4 4 44 0 21 28 28 31 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_4) (fun _ => v2_2_3_4) (fun _ => v2_2_4_3) (fun _ => v1_3_4_4) (by decide)
theorem v2_2_5_3 : Floor4 α 2 2 5 3 43 :=
  floor4_step 2 2 5 3 43 0 21 28 26 31 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_3) (fun _ => v2_2_4_3) (fun _ => v2_2_5_2) (fun _ => v1_3_5_3) (by decide)
theorem v2_2_6_2 : Floor4 α 2 2 6 2 43 :=
  floor4_step 2 2 6 2 43 0 21 26 29 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_2) (fun _ => v2_2_5_2) (fun _ => v2_2_6_1) (fun _ => v1_3_6_2) (by decide)
theorem v2_2_7_1 : Floor4 α 2 2 7 1 51 :=
  floor4_step 2 2 7 1 51 0 27 29 49 38 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_1) (fun _ => v2_2_6_1) (fun _ => v2_2_7_0) (fun _ => v1_3_7_1) (by decide)
theorem v2_2_8_0 : Floor4 α 2 2 8 0 82 :=
  floor4_step 2 2 8 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_0) (fun _ => v2_2_7_0) (fun _ => floor_zero _) (fun _ => v1_3_8_0) (by decide)
theorem v2_3_0_7 : Floor4 α 2 3 0 7 82 :=
  floor4_step 2 3 0 7 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_7) (fun _ => floor_zero _) (fun _ => v2_3_0_6) (fun _ => v1_4_0_7) (by decide)
theorem v2_3_1_6 : Floor4 α 2 3 1 6 57 :=
  floor4_step 2 3 1 6 57 0 29 49 34 42 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_6) (fun _ => v2_3_0_6) (fun _ => v2_3_1_5) (fun _ => v1_4_1_6) (by decide)
theorem v2_3_2_5 : Floor4 α 2 3 2 5 54 :=
  floor4_step 2 3 2 5 54 0 26 34 36 40 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_5) (fun _ => v2_3_1_5) (fun _ => v2_3_2_4) (fun _ => v1_4_2_5) (by decide)
theorem v2_3_3_4 : Floor4 α 2 3 3 4 57 :=
  floor4_step 2 3 3 4 57 0 28 36 38 41 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_4) (fun _ => v2_3_2_4) (fun _ => v2_3_3_3) (fun _ => v1_4_3_4) (by decide)
theorem v2_3_4_3 : Floor4 α 2 3 4 3 57 :=
  floor4_step 2 3 4 3 57 0 28 38 36 41 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_3) (fun _ => v2_3_3_3) (fun _ => v2_3_4_2) (fun _ => v1_4_4_3) (by decide)
theorem v2_3_5_2 : Floor4 α 2 3 5 2 54 :=
  floor4_step 2 3 5 2 54 0 26 36 34 40 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_2) (fun _ => v2_3_4_2) (fun _ => v2_3_5_1) (fun _ => v1_4_5_2) (by decide)
theorem v2_3_6_1 : Floor4 α 2 3 6 1 57 :=
  floor4_step 2 3 6 1 57 0 29 34 49 42 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_1) (fun _ => v2_3_5_1) (fun _ => v2_3_6_0) (fun _ => v1_4_6_1) (by decide)
theorem v2_3_7_0 : Floor4 α 2 3 7 0 82 :=
  floor4_step 2 3 7 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_7_0) (fun _ => v2_3_6_0) (fun _ => floor_zero _) (fun _ => v1_4_7_0) (by decide)
theorem v2_4_0_6 : Floor4 α 2 4 0 6 82 :=
  floor4_step 2 4 0 6 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_6) (fun _ => floor_zero _) (fun _ => v2_4_0_5) (fun _ => v1_5_0_6) (by decide)
theorem v2_4_1_5 : Floor4 α 2 4 1 5 65 :=
  floor4_step 2 4 1 5 65 0 34 49 41 48 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_5) (fun _ => v2_4_0_5) (fun _ => v2_4_1_4) (fun _ => v1_5_1_5) (by decide)
theorem v2_4_2_4 : Floor4 α 2 4 2 4 68 :=
  floor4_step 2 4 2 4 68 0 36 41 45 50 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_4) (fun _ => v2_4_1_4) (fun _ => v2_4_2_3) (fun _ => v1_5_2_4) (by decide)
theorem v2_4_3_3 : Floor4 α 2 4 3 3 70 :=
  floor4_step 2 4 3 3 70 0 38 45 45 52 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_3) (fun _ => v2_4_2_3) (fun _ => v2_4_3_2) (fun _ => v1_5_3_3) (by decide)
theorem v2_4_4_2 : Floor4 α 2 4 4 2 68 :=
  floor4_step 2 4 4 2 68 0 36 45 41 50 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_2) (fun _ => v2_4_3_2) (fun _ => v2_4_4_1) (fun _ => v1_5_4_2) (by decide)
theorem v2_4_5_1 : Floor4 α 2 4 5 1 65 :=
  floor4_step 2 4 5 1 65 0 34 41 49 48 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_1) (fun _ => v2_4_4_1) (fun _ => v2_4_5_0) (fun _ => v1_5_5_1) (by decide)
theorem v2_4_6_0 : Floor4 α 2 4 6 0 82 :=
  floor4_step 2 4 6 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_6_0) (fun _ => v2_4_5_0) (fun _ => floor_zero _) (fun _ => v1_5_6_0) (by decide)
theorem v2_5_0_5 : Floor4 α 2 5 0 5 82 :=
  floor4_step 2 5 0 5 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_5) (fun _ => floor_zero _) (fun _ => v2_5_0_4) (fun _ => v1_6_0_5) (by decide)
theorem v2_5_1_4 : Floor4 α 2 5 1 4 73 :=
  floor4_step 2 5 1 4 73 0 41 49 46 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_4) (fun _ => v2_5_0_4) (fun _ => v2_5_1_3) (fun _ => v1_6_1_4) (by decide)
theorem v2_5_2_3 : Floor4 α 2 5 2 3 78 :=
  floor4_step 2 5 2 3 78 0 45 46 49 58 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_3) (fun _ => v2_5_1_3) (fun _ => v2_5_2_2) (fun _ => v1_6_2_3) (by decide)
theorem v2_5_3_2 : Floor4 α 2 5 3 2 78 :=
  floor4_step 2 5 3 2 78 0 45 49 46 58 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_2) (fun _ => v2_5_2_2) (fun _ => v2_5_3_1) (fun _ => v1_6_3_2) (by decide)
theorem v2_5_4_1 : Floor4 α 2 5 4 1 73 :=
  floor4_step 2 5 4 1 73 0 41 46 49 54 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_1) (fun _ => v2_5_3_1) (fun _ => v2_5_4_0) (fun _ => v1_6_4_1) (by decide)
theorem v2_5_5_0 : Floor4 α 2 5 5 0 82 :=
  floor4_step 2 5 5 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_0) (fun _ => v2_5_4_0) (fun _ => floor_zero _) (fun _ => v1_6_5_0) (by decide)
theorem v2_6_0_4 : Floor4 α 2 6 0 4 82 :=
  floor4_step 2 6 0 4 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_4) (fun _ => floor_zero _) (fun _ => v2_6_0_3) (fun _ => v1_7_0_4) (by decide)
theorem v2_6_1_3 : Floor4 α 2 6 1 3 79 :=
  floor4_step 2 6 1 3 79 0 46 49 49 59 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_3) (fun _ => v2_6_0_3) (fun _ => v2_6_1_2) (fun _ => v1_7_1_3) (by decide)
theorem v2_6_2_2 : Floor4 α 2 6 2 2 82 :=
  floor4_step 2 6 2 2 82 0 49 49 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_2) (fun _ => v2_6_1_2) (fun _ => v2_6_2_1) (fun _ => v1_7_2_2) (by decide)
theorem v2_6_3_1 : Floor4 α 2 6 3 1 79 :=
  floor4_step 2 6 3 1 79 0 46 49 49 59 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_1) (fun _ => v2_6_2_1) (fun _ => v2_6_3_0) (fun _ => v1_7_3_1) (by decide)
theorem v2_6_4_0 : Floor4 α 2 6 4 0 82 :=
  floor4_step 2 6 4 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_4_0) (fun _ => v2_6_3_0) (fun _ => floor_zero _) (fun _ => v1_7_4_0) (by decide)
theorem v2_7_0_3 : Floor4 α 2 7 0 3 82 :=
  floor4_step 2 7 0 3 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_3) (fun _ => floor_zero _) (fun _ => v2_7_0_2) (fun _ => v1_8_0_3) (by decide)
theorem v2_7_1_2 : Floor4 α 2 7 1 2 82 :=
  floor4_step 2 7 1 2 82 0 49 49 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_2) (fun _ => v2_7_0_2) (fun _ => v2_7_1_1) (fun _ => v1_8_1_2) (by decide)
theorem v2_7_2_1 : Floor4 α 2 7 2 1 82 :=
  floor4_step 2 7 2 1 82 0 49 49 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_2_1) (fun _ => v2_7_1_1) (fun _ => v2_7_2_0) (fun _ => v1_8_2_1) (by decide)
theorem v2_7_3_0 : Floor4 α 2 7 3 0 82 :=
  floor4_step 2 7 3 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_3_0) (fun _ => v2_7_2_0) (fun _ => floor_zero _) (fun _ => v1_8_3_0) (by decide)
theorem v2_8_0_2 : Floor4 α 2 8 0 2 82 :=
  floor4_step 2 8 0 2 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_2) (fun _ => floor_zero _) (fun _ => v2_8_0_1) (fun _ => v1_9_0_2) (by decide)
theorem v2_8_1_1 : Floor4 α 2 8 1 1 82 :=
  floor4_step 2 8 1 1 82 0 49 49 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_1_1) (fun _ => v2_8_0_1) (fun _ => v2_8_1_0) (fun _ => v1_9_1_1) (by decide)
theorem v2_8_2_0 : Floor4 α 2 8 2 0 82 :=
  floor4_step 2 8 2 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_2_0) (fun _ => v2_8_1_0) (fun _ => floor_zero _) (fun _ => v1_9_2_0) (by decide)
theorem v2_9_0_1 : Floor4 α 2 9 0 1 82 :=
  floor4_step 2 9 0 1 82 0 49 0 49 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_0_1) (fun _ => floor_zero _) (fun _ => v2_9_0_0) (fun _ => v1_10_0_1) (by decide)
theorem v2_9_1_0 : Floor4 α 2 9 1 0 82 :=
  floor4_step 2 9 1 0 82 0 49 49 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_1_0) (fun _ => v2_9_0_0) (fun _ => floor_zero _) (fun _ => v1_10_1_0) (by decide)
theorem v2_10_0_0 : Floor4 α 2 10 0 0 82 :=
  floor4_step 2 10 0 0 82 0 49 0 0 61 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_9_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_11_0_0) (by decide)
theorem v3_0_0_8 : Floor4 α 3 0 0 8 65 :=
  floor4_step 3 0 0 8 65 0 0 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_7) (fun _ => v2_1_0_8) (by decide)
theorem v3_0_1_7 : Floor4 α 3 0 1 7 36 :=
  floor4_step 3 0 1 7 36 0 0 36 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_7) (fun _ => v3_0_1_6) (fun _ => v2_1_1_7) (by decide)
theorem v3_0_2_6 : Floor4 α 3 0 2 6 30 :=
  floor4_step 3 0 2 6 30 0 0 18 17 21 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_6) (fun _ => v3_0_2_5) (fun _ => v2_1_2_6) (by decide)
theorem v3_0_3_5 : Floor4 α 3 0 3 5 31 :=
  floor4_step 3 0 3 5 31 0 0 17 19 21 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_5) (fun _ => v3_0_3_4) (fun _ => v2_1_3_5) (by decide)
theorem v3_0_4_4 : Floor4 α 3 0 4 4 31 :=
  floor4_step 3 0 4 4 31 0 0 19 19 21 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_4) (fun _ => v3_0_4_3) (fun _ => v2_1_4_4) (by decide)
theorem v3_0_5_3 : Floor4 α 3 0 5 3 31 :=
  floor4_step 3 0 5 3 31 0 0 19 17 21 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_3) (fun _ => v3_0_5_2) (fun _ => v2_1_5_3) (by decide)
theorem v3_0_6_2 : Floor4 α 3 0 6 2 30 :=
  floor4_step 3 0 6 2 30 0 0 17 18 21 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_2) (fun _ => v3_0_6_1) (fun _ => v2_1_6_2) (by decide)
theorem v3_0_7_1 : Floor4 α 3 0 7 1 36 :=
  floor4_step 3 0 7 1 36 0 0 18 36 27 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_1) (fun _ => v3_0_7_0) (fun _ => v2_1_7_1) (by decide)
theorem v3_0_8_0 : Floor4 α 3 0 8 0 65 :=
  floor4_step 3 0 8 0 65 0 0 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_0) (fun _ => floor_zero _) (fun _ => v2_1_8_0) (by decide)
theorem v3_1_0_7 : Floor4 α 3 1 0 7 65 :=
  floor4_step 3 1 0 7 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_7) (fun _ => floor_zero _) (fun _ => v3_1_0_6) (fun _ => v2_2_0_7) (by decide)
theorem v3_1_1_6 : Floor4 α 3 1 1 6 40 :=
  floor4_step 3 1 1 6 40 0 18 36 22 29 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_6) (fun _ => v3_1_0_6) (fun _ => v3_1_1_5) (fun _ => v2_2_1_6) (by decide)
theorem v3_1_2_5 : Floor4 α 3 1 2 5 37 :=
  floor4_step 3 1 2 5 37 0 17 22 23 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_5) (fun _ => v3_1_1_5) (fun _ => v3_1_2_4) (fun _ => v2_2_2_5) (by decide)
theorem v3_1_3_4 : Floor4 α 3 1 3 4 40 :=
  floor4_step 3 1 3 4 40 0 19 23 26 28 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_4) (fun _ => v3_1_2_4) (fun _ => v3_1_3_3) (fun _ => v2_2_3_4) (by decide)
theorem v3_1_4_3 : Floor4 α 3 1 4 3 40 :=
  floor4_step 3 1 4 3 40 0 19 26 23 28 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_3) (fun _ => v3_1_3_3) (fun _ => v3_1_4_2) (fun _ => v2_2_4_3) (by decide)
theorem v3_1_5_2 : Floor4 α 3 1 5 2 37 :=
  floor4_step 3 1 5 2 37 0 17 23 22 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_2) (fun _ => v3_1_4_2) (fun _ => v3_1_5_1) (fun _ => v2_2_5_2) (by decide)
theorem v3_1_6_1 : Floor4 α 3 1 6 1 40 :=
  floor4_step 3 1 6 1 40 0 18 22 36 29 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_1) (fun _ => v3_1_5_1) (fun _ => v3_1_6_0) (fun _ => v2_2_6_1) (by decide)
theorem v3_1_7_0 : Floor4 α 3 1 7 0 65 :=
  floor4_step 3 1 7 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_0) (fun _ => v3_1_6_0) (fun _ => floor_zero _) (fun _ => v2_2_7_0) (by decide)
theorem v3_2_0_6 : Floor4 α 3 2 0 6 65 :=
  floor4_step 3 2 0 6 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_6) (fun _ => floor_zero _) (fun _ => v3_2_0_5) (fun _ => v2_3_0_6) (by decide)
theorem v3_2_1_5 : Floor4 α 3 2 1 5 48 :=
  floor4_step 3 2 1 5 48 0 22 36 28 34 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_5) (fun _ => v3_2_0_5) (fun _ => v3_2_1_4) (fun _ => v2_3_1_5) (by decide)
theorem v3_2_2_4 : Floor4 α 3 2 2 4 50 :=
  floor4_step 3 2 2 4 50 0 23 28 32 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_4) (fun _ => v3_2_1_4) (fun _ => v3_2_2_3) (fun _ => v2_3_2_4) (by decide)
theorem v3_2_3_3 : Floor4 α 3 2 3 3 53 :=
  floor4_step 3 2 3 3 53 0 26 32 32 38 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_3) (fun _ => v3_2_2_3) (fun _ => v3_2_3_2) (fun _ => v2_3_3_3) (by decide)
theorem v3_2_4_2 : Floor4 α 3 2 4 2 50 :=
  floor4_step 3 2 4 2 50 0 23 32 28 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_2) (fun _ => v3_2_3_2) (fun _ => v3_2_4_1) (fun _ => v2_3_4_2) (by decide)
theorem v3_2_5_1 : Floor4 α 3 2 5 1 48 :=
  floor4_step 3 2 5 1 48 0 22 28 36 34 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_1) (fun _ => v3_2_4_1) (fun _ => v3_2_5_0) (fun _ => v2_3_5_1) (by decide)
theorem v3_2_6_0 : Floor4 α 3 2 6 0 65 :=
  floor4_step 3 2 6 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_0) (fun _ => v3_2_5_0) (fun _ => floor_zero _) (fun _ => v2_3_6_0) (by decide)
theorem v3_3_0_5 : Floor4 α 3 3 0 5 65 :=
  floor4_step 3 3 0 5 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_5) (fun _ => floor_zero _) (fun _ => v3_3_0_4) (fun _ => v2_4_0_5) (by decide)
theorem v3_3_1_4 : Floor4 α 3 3 1 4 56 :=
  floor4_step 3 3 1 4 56 0 28 36 33 41 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_4) (fun _ => v3_3_0_4) (fun _ => v3_3_1_3) (fun _ => v2_4_1_4) (by decide)
theorem v3_3_2_3 : Floor4 α 3 3 2 3 60 :=
  floor4_step 3 3 2 3 60 0 32 33 36 45 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_3) (fun _ => v3_3_1_3) (fun _ => v3_3_2_2) (fun _ => v2_4_2_3) (by decide)
theorem v3_3_3_2 : Floor4 α 3 3 3 2 60 :=
  floor4_step 3 3 3 2 60 0 32 36 33 45 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_2) (fun _ => v3_3_2_2) (fun _ => v3_3_3_1) (fun _ => v2_4_3_2) (by decide)
theorem v3_3_4_1 : Floor4 α 3 3 4 1 56 :=
  floor4_step 3 3 4 1 56 0 28 33 36 41 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_1) (fun _ => v3_3_3_1) (fun _ => v3_3_4_0) (fun _ => v2_4_4_1) (by decide)
theorem v3_3_5_0 : Floor4 α 3 3 5 0 65 :=
  floor4_step 3 3 5 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_5_0) (fun _ => v3_3_4_0) (fun _ => floor_zero _) (fun _ => v2_4_5_0) (by decide)
theorem v3_4_0_4 : Floor4 α 3 4 0 4 65 :=
  floor4_step 3 4 0 4 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_4) (fun _ => floor_zero _) (fun _ => v3_4_0_3) (fun _ => v2_5_0_4) (by decide)
theorem v3_4_1_3 : Floor4 α 3 4 1 3 62 :=
  floor4_step 3 4 1 3 62 0 33 36 36 46 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_3) (fun _ => v3_4_0_3) (fun _ => v3_4_1_2) (fun _ => v2_5_1_3) (by decide)
theorem v3_4_2_2 : Floor4 α 3 4 2 2 65 :=
  floor4_step 3 4 2 2 65 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_2) (fun _ => v3_4_1_2) (fun _ => v3_4_2_1) (fun _ => v2_5_2_2) (by decide)
theorem v3_4_3_1 : Floor4 α 3 4 3 1 62 :=
  floor4_step 3 4 3 1 62 0 33 36 36 46 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_1) (fun _ => v3_4_2_1) (fun _ => v3_4_3_0) (fun _ => v2_5_3_1) (by decide)
theorem v3_4_4_0 : Floor4 α 3 4 4 0 65 :=
  floor4_step 3 4 4 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_4_0) (fun _ => v3_4_3_0) (fun _ => floor_zero _) (fun _ => v2_5_4_0) (by decide)
theorem v3_5_0_3 : Floor4 α 3 5 0 3 65 :=
  floor4_step 3 5 0 3 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_3) (fun _ => floor_zero _) (fun _ => v3_5_0_2) (fun _ => v2_6_0_3) (by decide)
theorem v3_5_1_2 : Floor4 α 3 5 1 2 65 :=
  floor4_step 3 5 1 2 65 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_2) (fun _ => v3_5_0_2) (fun _ => v3_5_1_1) (fun _ => v2_6_1_2) (by decide)
theorem v3_5_2_1 : Floor4 α 3 5 2 1 65 :=
  floor4_step 3 5 2 1 65 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_1) (fun _ => v3_5_1_1) (fun _ => v3_5_2_0) (fun _ => v2_6_2_1) (by decide)
theorem v3_5_3_0 : Floor4 α 3 5 3 0 65 :=
  floor4_step 3 5 3 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_0) (fun _ => v3_5_2_0) (fun _ => floor_zero _) (fun _ => v2_6_3_0) (by decide)
theorem v3_6_0_2 : Floor4 α 3 6 0 2 65 :=
  floor4_step 3 6 0 2 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_2) (fun _ => floor_zero _) (fun _ => v3_6_0_1) (fun _ => v2_7_0_2) (by decide)
theorem v3_6_1_1 : Floor4 α 3 6 1 1 65 :=
  floor4_step 3 6 1 1 65 0 36 36 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_1) (fun _ => v3_6_0_1) (fun _ => v3_6_1_0) (fun _ => v2_7_1_1) (by decide)
theorem v3_6_2_0 : Floor4 α 3 6 2 0 65 :=
  floor4_step 3 6 2 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_2_0) (fun _ => v3_6_1_0) (fun _ => floor_zero _) (fun _ => v2_7_2_0) (by decide)
theorem v3_7_0_1 : Floor4 α 3 7 0 1 65 :=
  floor4_step 3 7 0 1 65 0 36 0 36 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_0_1) (fun _ => floor_zero _) (fun _ => v3_7_0_0) (fun _ => v2_8_0_1) (by decide)
theorem v3_7_1_0 : Floor4 α 3 7 1 0 65 :=
  floor4_step 3 7 1 0 65 0 36 36 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_1_0) (fun _ => v3_7_0_0) (fun _ => floor_zero _) (fun _ => v2_8_1_0) (by decide)
theorem v3_8_0_0 : Floor4 α 3 8 0 0 65 :=
  floor4_step 3 8 0 0 65 0 36 0 0 49 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_9_0_0) (by decide)
theorem v4_0_0_6 : Floor4 α 4 0 0 6 49 :=
  floor4_step 4 0 0 6 49 0 0 0 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_5) (fun _ => v3_1_0_6) (by decide)
theorem v4_0_1_5 : Floor4 α 4 0 1 5 32 :=
  floor4_step 4 0 1 5 32 0 0 25 17 22 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_5) (fun _ => v4_0_1_4) (fun _ => v3_1_1_5) (by decide)
theorem v4_0_2_4 : Floor4 α 4 0 2 4 34 :=
  floor4_step 4 0 2 4 34 0 0 17 21 23 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_4) (fun _ => v4_0_2_3) (fun _ => v3_1_2_4) (by decide)
theorem v4_0_3_3 : Floor4 α 4 0 3 3 38 :=
  floor4_step 4 0 3 3 38 0 0 21 21 26 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_3) (fun _ => v4_0_3_2) (fun _ => v3_1_3_3) (by decide)
theorem v4_0_4_2 : Floor4 α 4 0 4 2 34 :=
  floor4_step 4 0 4 2 34 0 0 21 17 23 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_2) (fun _ => v4_0_4_1) (fun _ => v3_1_4_2) (by decide)
theorem v4_0_5_1 : Floor4 α 4 0 5 1 32 :=
  floor4_step 4 0 5 1 32 0 0 17 25 22 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_1) (fun _ => v4_0_5_0) (fun _ => v3_1_5_1) (by decide)
theorem v4_0_6_0 : Floor4 α 4 0 6 0 49 :=
  floor4_step 4 0 6 0 49 0 0 25 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_0) (fun _ => floor_zero _) (fun _ => v3_1_6_0) (by decide)
theorem v4_1_0_5 : Floor4 α 4 1 0 5 49 :=
  floor4_step 4 1 0 5 49 0 25 0 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_5) (fun _ => floor_zero _) (fun _ => v4_1_0_4) (fun _ => v3_2_0_5) (by decide)
theorem v4_1_1_4 : Floor4 α 4 1 1 4 40 :=
  floor4_step 4 1 1 4 40 0 17 25 22 28 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_4) (fun _ => v4_1_0_4) (fun _ => v4_1_1_3) (fun _ => v3_2_1_4) (by decide)
theorem v4_1_2_3 : Floor4 α 4 1 2 3 44 :=
  floor4_step 4 1 2 3 44 0 21 22 25 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_3) (fun _ => v4_1_1_3) (fun _ => v4_1_2_2) (fun _ => v3_2_2_3) (by decide)
theorem v4_1_3_2 : Floor4 α 4 1 3 2 44 :=
  floor4_step 4 1 3 2 44 0 21 25 22 32 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_2) (fun _ => v4_1_2_2) (fun _ => v4_1_3_1) (fun _ => v3_2_3_2) (by decide)
theorem v4_1_4_1 : Floor4 α 4 1 4 1 40 :=
  floor4_step 4 1 4 1 40 0 17 22 25 28 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_1) (fun _ => v4_1_3_1) (fun _ => v4_1_4_0) (fun _ => v3_2_4_1) (by decide)
theorem v4_1_5_0 : Floor4 α 4 1 5 0 49 :=
  floor4_step 4 1 5 0 49 0 25 25 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_0) (fun _ => v4_1_4_0) (fun _ => floor_zero _) (fun _ => v3_2_5_0) (by decide)
theorem v4_2_0_4 : Floor4 α 4 2 0 4 49 :=
  floor4_step 4 2 0 4 49 0 25 0 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_4) (fun _ => floor_zero _) (fun _ => v4_2_0_3) (fun _ => v3_3_0_4) (by decide)
theorem v4_2_1_3 : Floor4 α 4 2 1 3 46 :=
  floor4_step 4 2 1 3 46 0 22 25 25 33 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_3) (fun _ => v4_2_0_3) (fun _ => v4_2_1_2) (fun _ => v3_3_1_3) (by decide)
theorem v4_2_2_2 : Floor4 α 4 2 2 2 49 :=
  floor4_step 4 2 2 2 49 0 25 25 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_2) (fun _ => v4_2_1_2) (fun _ => v4_2_2_1) (fun _ => v3_3_2_2) (by decide)
theorem v4_2_3_1 : Floor4 α 4 2 3 1 46 :=
  floor4_step 4 2 3 1 46 0 22 25 25 33 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_1) (fun _ => v4_2_2_1) (fun _ => v4_2_3_0) (fun _ => v3_3_3_1) (by decide)
theorem v4_2_4_0 : Floor4 α 4 2 4 0 49 :=
  floor4_step 4 2 4 0 49 0 25 25 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_0) (fun _ => v4_2_3_0) (fun _ => floor_zero _) (fun _ => v3_3_4_0) (by decide)
theorem v4_3_0_3 : Floor4 α 4 3 0 3 49 :=
  floor4_step 4 3 0 3 49 0 25 0 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_3) (fun _ => floor_zero _) (fun _ => v4_3_0_2) (fun _ => v3_4_0_3) (by decide)
theorem v4_3_1_2 : Floor4 α 4 3 1 2 49 :=
  floor4_step 4 3 1 2 49 0 25 25 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_2) (fun _ => v4_3_0_2) (fun _ => v4_3_1_1) (fun _ => v3_4_1_2) (by decide)
theorem v4_3_2_1 : Floor4 α 4 3 2 1 49 :=
  floor4_step 4 3 2 1 49 0 25 25 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_1) (fun _ => v4_3_1_1) (fun _ => v4_3_2_0) (fun _ => v3_4_2_1) (by decide)
theorem v4_3_3_0 : Floor4 α 4 3 3 0 49 :=
  floor4_step 4 3 3 0 49 0 25 25 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_3_0) (fun _ => v4_3_2_0) (fun _ => floor_zero _) (fun _ => v3_4_3_0) (by decide)
theorem v4_4_0_2 : Floor4 α 4 4 0 2 49 :=
  floor4_step 4 4 0 2 49 0 25 0 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_2) (fun _ => floor_zero _) (fun _ => v4_4_0_1) (fun _ => v3_5_0_2) (by decide)
theorem v4_4_1_1 : Floor4 α 4 4 1 1 49 :=
  floor4_step 4 4 1 1 49 0 25 25 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_1) (fun _ => v4_4_0_1) (fun _ => v4_4_1_0) (fun _ => v3_5_1_1) (by decide)
theorem v4_4_2_0 : Floor4 α 4 4 2 0 49 :=
  floor4_step 4 4 2 0 49 0 25 25 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_2_0) (fun _ => v4_4_1_0) (fun _ => floor_zero _) (fun _ => v3_5_2_0) (by decide)
theorem v4_5_0_1 : Floor4 α 4 5 0 1 49 :=
  floor4_step 4 5 0 1 49 0 25 0 25 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_1) (fun _ => floor_zero _) (fun _ => v4_5_0_0) (fun _ => v3_6_0_1) (by decide)
theorem v4_5_1_0 : Floor4 α 4 5 1 0 49 :=
  floor4_step 4 5 1 0 49 0 25 25 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_0) (fun _ => v4_5_0_0) (fun _ => floor_zero _) (fun _ => v3_6_1_0) (by decide)
theorem v4_6_0_0 : Floor4 α 4 6 0 0 49 :=
  floor4_step 4 6 0 0 49 0 25 0 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_7_0_0) (by decide)
theorem v5_0_0_4 : Floor4 α 5 0 0 4 36 :=
  floor4_step 5 0 0 4 36 0 0 0 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_3) (fun _ => v4_1_0_4) (by decide)
theorem v5_0_1_3 : Floor4 α 5 0 1 3 32 :=
  floor4_step 5 0 1 3 32 0 0 17 17 22 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_3) (fun _ => v5_0_1_2) (fun _ => v4_1_1_3) (by decide)
theorem v5_0_2_2 : Floor4 α 5 0 2 2 36 :=
  floor4_step 5 0 2 2 36 0 0 17 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_2) (fun _ => v5_0_2_1) (fun _ => v4_1_2_2) (by decide)
theorem v5_0_3_1 : Floor4 α 5 0 3 1 32 :=
  floor4_step 5 0 3 1 32 0 0 17 17 22 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_1) (fun _ => v5_0_3_0) (fun _ => v4_1_3_1) (by decide)
theorem v5_0_4_0 : Floor4 α 5 0 4 0 36 :=
  floor4_step 5 0 4 0 36 0 0 17 0 25 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_0) (fun _ => floor_zero _) (fun _ => v4_1_4_0) (by decide)
theorem v5_1_0_3 : Floor4 α 5 1 0 3 36 :=
  floor4_step 5 1 0 3 36 0 17 0 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_3) (fun _ => floor_zero _) (fun _ => v5_1_0_2) (fun _ => v4_2_0_3) (by decide)
theorem v5_1_1_2 : Floor4 α 5 1 1 2 36 :=
  floor4_step 5 1 1 2 36 0 17 17 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_2) (fun _ => v5_1_0_2) (fun _ => v5_1_1_1) (fun _ => v4_2_1_2) (by decide)
theorem v5_1_2_1 : Floor4 α 5 1 2 1 36 :=
  floor4_step 5 1 2 1 36 0 17 17 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_1) (fun _ => v5_1_1_1) (fun _ => v5_1_2_0) (fun _ => v4_2_2_1) (by decide)
theorem v5_1_3_0 : Floor4 α 5 1 3 0 36 :=
  floor4_step 5 1 3 0 36 0 17 17 0 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_0) (fun _ => v5_1_2_0) (fun _ => floor_zero _) (fun _ => v4_2_3_0) (by decide)
theorem v5_2_0_2 : Floor4 α 5 2 0 2 36 :=
  floor4_step 5 2 0 2 36 0 17 0 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_2) (fun _ => floor_zero _) (fun _ => v5_2_0_1) (fun _ => v4_3_0_2) (by decide)
theorem v5_2_1_1 : Floor4 α 5 2 1 1 36 :=
  floor4_step 5 2 1 1 36 0 17 17 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_1) (fun _ => v5_2_0_1) (fun _ => v5_2_1_0) (fun _ => v4_3_1_1) (by decide)
theorem v5_2_2_0 : Floor4 α 5 2 2 0 36 :=
  floor4_step 5 2 2 0 36 0 17 17 0 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_0) (fun _ => v5_2_1_0) (fun _ => floor_zero _) (fun _ => v4_3_2_0) (by decide)
theorem v5_3_0_1 : Floor4 α 5 3 0 1 36 :=
  floor4_step 5 3 0 1 36 0 17 0 17 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_1) (fun _ => floor_zero _) (fun _ => v5_3_0_0) (fun _ => v4_4_0_1) (by decide)
theorem v5_3_1_0 : Floor4 α 5 3 1 0 36 :=
  floor4_step 5 3 1 0 36 0 17 17 0 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_1_0) (fun _ => v5_3_0_0) (fun _ => floor_zero _) (fun _ => v4_4_1_0) (by decide)
theorem v5_4_0_0 : Floor4 α 5 4 0 0 36 :=
  floor4_step 5 4 0 0 36 0 17 0 0 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_5_0_0) (by decide)
theorem v6_0_0_2 : Floor4 α 6 0 0 2 27 :=
  floor4_step 6 0 0 2 27 8 0 0 16 0 (by decide)
    (fun _ => v5_0_0_2) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_1) (fun _ => floor_zero _) (by decide)
theorem v6_0_1_1 : Floor4 α 6 0 1 1 27 :=
  floor4_step 6 0 1 1 27 8 0 16 16 0 (by decide)
    (fun _ => v5_0_1_1) (fun _ => floor_zero _) (fun _ => v6_0_0_1) (fun _ => v6_0_1_0) (fun _ => floor_zero _) (by decide)
theorem v6_0_2_0 : Floor4 α 6 0 2 0 27 :=
  floor4_step 6 0 2 0 27 8 0 16 0 0 (by decide)
    (fun _ => v5_0_2_0) (fun _ => floor_zero _) (fun _ => v6_0_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v6_1_0_1 : Floor4 α 6 1 0 1 27 :=
  floor4_step 6 1 0 1 27 8 16 0 16 0 (by decide)
    (fun _ => v5_1_0_1) (fun _ => v6_0_0_1) (fun _ => floor_zero _) (fun _ => v6_1_0_0) (fun _ => floor_zero _) (by decide)
theorem v6_1_1_0 : Floor4 α 6 1 1 0 27 :=
  floor4_step 6 1 1 0 27 8 16 16 0 0 (by decide)
    (fun _ => v5_1_1_0) (fun _ => v6_0_1_0) (fun _ => v6_1_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v6_2_0_0 : Floor4 α 6 2 0 0 27 :=
  floor4_step 6 2 0 0 27 8 16 0 0 0 (by decide)
    (fun _ => v5_2_0_0) (fun _ => v6_1_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v7_0_0_0 : Floor4 α 7 0 0 0 32 :=
  floor4_base 7 0 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
