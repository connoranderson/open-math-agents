import SevenMixedTable25M10
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_1_0_10 : Floor4 α 0 1 0 10 26 :=
  floor4_step 0 1 0 10 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_10) (fun _ => floor_zero _) (fun _ => v0_1_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_0 : Floor4 α 0 1 10 0 26 :=
  floor4_step 0 1 10 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_0) (fun _ => v0_1_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_9 : Floor4 α 0 2 0 9 26 :=
  floor4_step 0 2 0 9 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_9) (fun _ => floor_zero _) (fun _ => v0_2_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_8 : Floor4 α 0 2 1 8 14 :=
  floor4_step 0 2 1 8 14 0 7 14 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_8) (fun _ => v0_2_0_8) (fun _ => v0_2_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_1 : Floor4 α 0 2 8 1 14 :=
  floor4_step 0 2 8 1 14 0 7 7 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_1) (fun _ => v0_2_7_1) (fun _ => v0_2_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_0 : Floor4 α 0 2 9 0 26 :=
  floor4_step 0 2 9 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_0) (fun _ => v0_2_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_8 : Floor4 α 0 3 0 8 26 :=
  floor4_step 0 3 0 8 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_8) (fun _ => floor_zero _) (fun _ => v0_3_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_7 : Floor4 α 0 3 1 7 14 :=
  floor4_step 0 3 1 7 14 0 7 14 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_7) (fun _ => v0_3_0_7) (fun _ => v0_3_1_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_6 : Floor4 α 0 3 2 6 12 :=
  floor4_step 0 3 2 6 12 0 6 7 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_6) (fun _ => v0_3_1_6) (fun _ => v0_3_2_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_5 : Floor4 α 0 3 3 5 11 :=
  floor4_step 0 3 3 5 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_5) (fun _ => v0_3_2_5) (fun _ => v0_3_3_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_4 : Floor4 α 0 3 4 4 11 :=
  floor4_step 0 3 4 4 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_4) (fun _ => v0_3_3_4) (fun _ => v0_3_4_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_3 : Floor4 α 0 3 5 3 11 :=
  floor4_step 0 3 5 3 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_3) (fun _ => v0_3_4_3) (fun _ => v0_3_5_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_2 : Floor4 α 0 3 6 2 12 :=
  floor4_step 0 3 6 2 12 0 6 6 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_2) (fun _ => v0_3_5_2) (fun _ => v0_3_6_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_1 : Floor4 α 0 3 7 1 14 :=
  floor4_step 0 3 7 1 14 0 7 7 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_1) (fun _ => v0_3_6_1) (fun _ => v0_3_7_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_0 : Floor4 α 0 3 8 0 26 :=
  floor4_step 0 3 8 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_0) (fun _ => v0_3_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_7 : Floor4 α 0 4 0 7 26 :=
  floor4_step 0 4 0 7 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_7) (fun _ => floor_zero _) (fun _ => v0_4_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_6 : Floor4 α 0 4 1 6 15 :=
  floor4_step 0 4 1 6 15 0 7 14 8 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_6) (fun _ => v0_4_0_6) (fun _ => v0_4_1_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_5 : Floor4 α 0 4 2 5 14 :=
  floor4_step 0 4 2 5 14 0 6 8 8 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_5) (fun _ => v0_4_1_5) (fun _ => v0_4_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_4 : Floor4 α 0 4 3 4 14 :=
  floor4_step 0 4 3 4 14 0 6 8 9 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_4) (fun _ => v0_4_2_4) (fun _ => v0_4_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_3 : Floor4 α 0 4 4 3 14 :=
  floor4_step 0 4 4 3 14 0 6 9 8 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_3) (fun _ => v0_4_3_3) (fun _ => v0_4_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_2 : Floor4 α 0 4 5 2 14 :=
  floor4_step 0 4 5 2 14 0 6 8 8 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_2) (fun _ => v0_4_4_2) (fun _ => v0_4_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_1 : Floor4 α 0 4 6 1 15 :=
  floor4_step 0 4 6 1 15 0 7 8 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_1) (fun _ => v0_4_5_1) (fun _ => v0_4_6_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_0 : Floor4 α 0 4 7 0 26 :=
  floor4_step 0 4 7 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_0) (fun _ => v0_4_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_6 : Floor4 α 0 5 0 6 26 :=
  floor4_step 0 5 0 6 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_6) (fun _ => floor_zero _) (fun _ => v0_5_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_5 : Floor4 α 0 5 1 5 19 :=
  floor4_step 0 5 1 5 19 0 8 14 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_5) (fun _ => v0_5_0_5) (fun _ => v0_5_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_4 : Floor4 α 0 5 2 4 19 :=
  floor4_step 0 5 2 4 19 0 8 11 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_4) (fun _ => v0_5_1_4) (fun _ => v0_5_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_3 : Floor4 α 0 5 3 3 20 :=
  floor4_step 0 5 3 3 20 0 9 12 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_3) (fun _ => v0_5_2_3) (fun _ => v0_5_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_2 : Floor4 α 0 5 4 2 19 :=
  floor4_step 0 5 4 2 19 0 8 12 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_2) (fun _ => v0_5_3_2) (fun _ => v0_5_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_1 : Floor4 α 0 5 5 1 19 :=
  floor4_step 0 5 5 1 19 0 8 11 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_1) (fun _ => v0_5_4_1) (fun _ => v0_5_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_0 : Floor4 α 0 5 6 0 26 :=
  floor4_step 0 5 6 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_0) (fun _ => v0_5_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_5 : Floor4 α 0 6 0 5 26 :=
  floor4_step 0 6 0 5 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_5) (fun _ => floor_zero _) (fun _ => v0_6_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_4 : Floor4 α 0 6 1 4 22 :=
  floor4_step 0 6 1 4 22 0 11 14 13 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_4) (fun _ => v0_6_0_4) (fun _ => v0_6_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_3 : Floor4 α 0 6 2 3 24 :=
  floor4_step 0 6 2 3 24 0 12 13 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_3) (fun _ => v0_6_1_3) (fun _ => v0_6_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_2 : Floor4 α 0 6 3 2 24 :=
  floor4_step 0 6 3 2 24 0 12 14 13 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_2) (fun _ => v0_6_2_2) (fun _ => v0_6_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_1 : Floor4 α 0 6 4 1 22 :=
  floor4_step 0 6 4 1 22 0 11 13 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_1) (fun _ => v0_6_3_1) (fun _ => v0_6_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_0 : Floor4 α 0 6 5 0 26 :=
  floor4_step 0 6 5 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_0) (fun _ => v0_6_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_4 : Floor4 α 0 7 0 4 26 :=
  floor4_step 0 7 0 4 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_4) (fun _ => floor_zero _) (fun _ => v0_7_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_3 : Floor4 α 0 7 1 3 25 :=
  floor4_step 0 7 1 3 25 0 13 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_3) (fun _ => v0_7_0_3) (fun _ => v0_7_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_2 : Floor4 α 0 7 2 2 26 :=
  floor4_step 0 7 2 2 26 0 14 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_2) (fun _ => v0_7_1_2) (fun _ => v0_7_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_1 : Floor4 α 0 7 3 1 25 :=
  floor4_step 0 7 3 1 25 0 13 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_1) (fun _ => v0_7_2_1) (fun _ => v0_7_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_0 : Floor4 α 0 7 4 0 26 :=
  floor4_step 0 7 4 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_0) (fun _ => v0_7_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_3 : Floor4 α 0 8 0 3 26 :=
  floor4_step 0 8 0 3 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_3) (fun _ => floor_zero _) (fun _ => v0_8_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_2 : Floor4 α 0 8 1 2 26 :=
  floor4_step 0 8 1 2 26 0 14 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_2) (fun _ => v0_8_0_2) (fun _ => v0_8_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_1 : Floor4 α 0 8 2 1 26 :=
  floor4_step 0 8 2 1 26 0 14 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_1) (fun _ => v0_8_1_1) (fun _ => v0_8_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_0 : Floor4 α 0 8 3 0 26 :=
  floor4_step 0 8 3 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_0) (fun _ => v0_8_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_2 : Floor4 α 0 9 0 2 26 :=
  floor4_step 0 9 0 2 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_2) (fun _ => floor_zero _) (fun _ => v0_9_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_1 : Floor4 α 0 9 1 1 26 :=
  floor4_step 0 9 1 1 26 0 14 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_1) (fun _ => v0_9_0_1) (fun _ => v0_9_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_2_0 : Floor4 α 0 9 2 0 26 :=
  floor4_step 0 9 2 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_2_0) (fun _ => v0_9_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_10_0_1 : Floor4 α 0 10 0 1 26 :=
  floor4_step 0 10 0 1 26 0 14 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_1) (fun _ => floor_zero _) (fun _ => v0_10_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_10_1_0 : Floor4 α 0 10 1 0 26 :=
  floor4_step 0 10 1 0 26 0 14 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_1_0) (fun _ => v0_10_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_11_0_0 : Floor4 α 0 11 0 0 26 :=
  floor4_step 0 11 0 0 26 0 14 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_3_0_6 : Floor4 α 1 3 0 6 20 :=
  floor4_step 1 3 0 6 20 7 10 0 10 0 (by decide)
    (fun _ => v0_3_0_6) (fun _ => v1_2_0_6) (fun _ => floor_zero _) (fun _ => v1_3_0_5) (fun _ => floor_zero _) (by decide)
theorem v1_3_1_5 : Floor4 α 1 3 1 5 11 :=
  floor4_step 1 3 1 5 11 0 4 10 5 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_1_5) (fun _ => v1_3_0_5) (fun _ => v1_3_1_4) (fun _ => v0_4_1_5) (by decide)
theorem v1_3_2_4 : Floor4 α 1 3 2 4 11 :=
  floor4_step 1 3 2 4 11 3 4 5 7 0 (by decide)
    (fun _ => v0_3_2_4) (fun _ => v1_2_2_4) (fun _ => v1_3_1_4) (fun _ => v1_3_2_3) (fun _ => floor_zero _) (by decide)
theorem v1_3_3_3 : Floor4 α 1 3 3 3 12 :=
  floor4_step 1 3 3 3 12 3 4 7 7 0 (by decide)
    (fun _ => v0_3_3_3) (fun _ => v1_2_3_3) (fun _ => v1_3_2_3) (fun _ => v1_3_3_2) (fun _ => floor_zero _) (by decide)
theorem v1_3_4_2 : Floor4 α 1 3 4 2 11 :=
  floor4_step 1 3 4 2 11 3 4 7 5 0 (by decide)
    (fun _ => v0_3_4_2) (fun _ => v1_2_4_2) (fun _ => v1_3_3_2) (fun _ => v1_3_4_1) (fun _ => floor_zero _) (by decide)
theorem v1_3_5_1 : Floor4 α 1 3 5 1 11 :=
  floor4_step 1 3 5 1 11 0 4 5 10 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_1) (fun _ => v1_3_4_1) (fun _ => v1_3_5_0) (fun _ => v0_4_5_1) (by decide)
theorem v1_3_6_0 : Floor4 α 1 3 6 0 20 :=
  floor4_step 1 3 6 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_3_6_0) (fun _ => v1_2_6_0) (fun _ => v1_3_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_4_0_5 : Floor4 α 1 4 0 5 20 :=
  floor4_step 1 4 0 5 20 7 10 0 10 0 (by decide)
    (fun _ => v0_4_0_5) (fun _ => v1_3_0_5) (fun _ => floor_zero _) (fun _ => v1_4_0_4) (fun _ => floor_zero _) (by decide)
theorem v1_4_1_4 : Floor4 α 1 4 1 4 14 :=
  floor4_step 1 4 1 4 14 4 5 10 8 0 (by decide)
    (fun _ => v0_4_1_4) (fun _ => v1_3_1_4) (fun _ => v1_4_0_4) (fun _ => v1_4_1_3) (fun _ => floor_zero _) (by decide)
theorem v1_4_2_3 : Floor4 α 1 4 2 3 17 :=
  floor4_step 1 4 2 3 17 0 7 8 10 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_3) (fun _ => v1_4_1_3) (fun _ => v1_4_2_2) (fun _ => v0_5_2_3) (by decide)
theorem v1_4_3_2 : Floor4 α 1 4 3 2 17 :=
  floor4_step 1 4 3 2 17 0 7 10 8 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_2) (fun _ => v1_4_2_2) (fun _ => v1_4_3_1) (fun _ => v0_5_3_2) (by decide)
theorem v1_4_4_1 : Floor4 α 1 4 4 1 14 :=
  floor4_step 1 4 4 1 14 4 5 8 10 0 (by decide)
    (fun _ => v0_4_4_1) (fun _ => v1_3_4_1) (fun _ => v1_4_3_1) (fun _ => v1_4_4_0) (fun _ => floor_zero _) (by decide)
theorem v1_4_5_0 : Floor4 α 1 4 5 0 20 :=
  floor4_step 1 4 5 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_4_5_0) (fun _ => v1_3_5_0) (fun _ => v1_4_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_4 : Floor4 α 1 5 0 4 20 :=
  floor4_step 1 5 0 4 20 7 10 0 10 0 (by decide)
    (fun _ => v0_5_0_4) (fun _ => v1_4_0_4) (fun _ => floor_zero _) (fun _ => v1_5_0_3) (fun _ => floor_zero _) (by decide)
theorem v1_5_1_3 : Floor4 α 1 5 1 3 18 :=
  floor4_step 1 5 1 3 18 6 8 10 10 0 (by decide)
    (fun _ => v0_5_1_3) (fun _ => v1_4_1_3) (fun _ => v1_5_0_3) (fun _ => v1_5_1_2) (fun _ => floor_zero _) (by decide)
theorem v1_5_2_2 : Floor4 α 1 5 2 2 20 :=
  floor4_step 1 5 2 2 20 7 10 10 10 0 (by decide)
    (fun _ => v0_5_2_2) (fun _ => v1_4_2_2) (fun _ => v1_5_1_2) (fun _ => v1_5_2_1) (fun _ => floor_zero _) (by decide)
theorem v1_5_3_1 : Floor4 α 1 5 3 1 18 :=
  floor4_step 1 5 3 1 18 6 8 10 10 0 (by decide)
    (fun _ => v0_5_3_1) (fun _ => v1_4_3_1) (fun _ => v1_5_2_1) (fun _ => v1_5_3_0) (fun _ => floor_zero _) (by decide)
theorem v1_5_4_0 : Floor4 α 1 5 4 0 20 :=
  floor4_step 1 5 4 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_5_4_0) (fun _ => v1_4_4_0) (fun _ => v1_5_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_6_0_3 : Floor4 α 1 6 0 3 20 :=
  floor4_step 1 6 0 3 20 7 10 0 10 0 (by decide)
    (fun _ => v0_6_0_3) (fun _ => v1_5_0_3) (fun _ => floor_zero _) (fun _ => v1_6_0_2) (fun _ => floor_zero _) (by decide)
theorem v1_6_1_2 : Floor4 α 1 6 1 2 20 :=
  floor4_step 1 6 1 2 20 7 10 10 10 0 (by decide)
    (fun _ => v0_6_1_2) (fun _ => v1_5_1_2) (fun _ => v1_6_0_2) (fun _ => v1_6_1_1) (fun _ => floor_zero _) (by decide)
theorem v1_6_2_1 : Floor4 α 1 6 2 1 20 :=
  floor4_step 1 6 2 1 20 7 10 10 10 0 (by decide)
    (fun _ => v0_6_2_1) (fun _ => v1_5_2_1) (fun _ => v1_6_1_1) (fun _ => v1_6_2_0) (fun _ => floor_zero _) (by decide)
theorem v1_6_3_0 : Floor4 α 1 6 3 0 20 :=
  floor4_step 1 6 3 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_6_3_0) (fun _ => v1_5_3_0) (fun _ => v1_6_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_7_0_2 : Floor4 α 1 7 0 2 20 :=
  floor4_step 1 7 0 2 20 7 10 0 10 0 (by decide)
    (fun _ => v0_7_0_2) (fun _ => v1_6_0_2) (fun _ => floor_zero _) (fun _ => v1_7_0_1) (fun _ => floor_zero _) (by decide)
theorem v1_7_1_1 : Floor4 α 1 7 1 1 20 :=
  floor4_step 1 7 1 1 20 7 10 10 10 0 (by decide)
    (fun _ => v0_7_1_1) (fun _ => v1_6_1_1) (fun _ => v1_7_0_1) (fun _ => v1_7_1_0) (fun _ => floor_zero _) (by decide)
theorem v1_7_2_0 : Floor4 α 1 7 2 0 20 :=
  floor4_step 1 7 2 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_7_2_0) (fun _ => v1_6_2_0) (fun _ => v1_7_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_8_0_1 : Floor4 α 1 8 0 1 20 :=
  floor4_step 1 8 0 1 20 7 10 0 10 0 (by decide)
    (fun _ => v0_8_0_1) (fun _ => v1_7_0_1) (fun _ => floor_zero _) (fun _ => v1_8_0_0) (fun _ => floor_zero _) (by decide)
theorem v1_8_1_0 : Floor4 α 1 8 1 0 20 :=
  floor4_step 1 8 1 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_8_1_0) (fun _ => v1_7_1_0) (fun _ => v1_8_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_9_0_0 : Floor4 α 1 9 0 0 20 :=
  floor4_step 1 9 0 0 20 7 10 0 0 0 (by decide)
    (fun _ => v0_9_0_0) (fun _ => v1_8_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_3_0_4 : Floor4 α 2 3 0 4 13 :=
  floor4_step 2 3 0 4 13 0 5 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_4) (fun _ => floor_zero _) (fun _ => v2_3_0_3) (fun _ => v1_4_0_4) (by decide)
theorem v2_3_1_3 : Floor4 α 2 3 1 3 11 :=
  floor4_step 2 3 1 3 11 0 3 5 5 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_3) (fun _ => v2_3_0_3) (fun _ => v2_3_1_2) (fun _ => v1_4_1_3) (by decide)
theorem v2_3_2_2 : Floor4 α 2 3 2 2 13 :=
  floor4_step 2 3 2 2 13 0 5 5 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_2) (fun _ => v2_3_1_2) (fun _ => v2_3_2_1) (fun _ => v1_4_2_2) (by decide)
theorem v2_3_3_1 : Floor4 α 2 3 3 1 11 :=
  floor4_step 2 3 3 1 11 0 3 5 5 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_1) (fun _ => v2_3_2_1) (fun _ => v2_3_3_0) (fun _ => v1_4_3_1) (by decide)
theorem v2_3_4_0 : Floor4 α 2 3 4 0 13 :=
  floor4_step 2 3 4 0 13 0 5 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_0) (fun _ => v2_3_3_0) (fun _ => floor_zero _) (fun _ => v1_4_4_0) (by decide)
theorem v2_4_0_3 : Floor4 α 2 4 0 3 13 :=
  floor4_step 2 4 0 3 13 0 5 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_3) (fun _ => floor_zero _) (fun _ => v2_4_0_2) (fun _ => v1_5_0_3) (by decide)
theorem v2_4_1_2 : Floor4 α 2 4 1 2 13 :=
  floor4_step 2 4 1 2 13 0 5 5 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_2) (fun _ => v2_4_0_2) (fun _ => v2_4_1_1) (fun _ => v1_5_1_2) (by decide)
theorem v2_4_2_1 : Floor4 α 2 4 2 1 13 :=
  floor4_step 2 4 2 1 13 0 5 5 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_1) (fun _ => v2_4_1_1) (fun _ => v2_4_2_0) (fun _ => v1_5_2_1) (by decide)
theorem v2_4_3_0 : Floor4 α 2 4 3 0 13 :=
  floor4_step 2 4 3 0 13 0 5 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_0) (fun _ => v2_4_2_0) (fun _ => floor_zero _) (fun _ => v1_5_3_0) (by decide)
theorem v2_5_0_2 : Floor4 α 2 5 0 2 13 :=
  floor4_step 2 5 0 2 13 0 5 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_2) (fun _ => floor_zero _) (fun _ => v2_5_0_1) (fun _ => v1_6_0_2) (by decide)
theorem v2_5_1_1 : Floor4 α 2 5 1 1 13 :=
  floor4_step 2 5 1 1 13 0 5 5 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_1) (fun _ => v2_5_0_1) (fun _ => v2_5_1_0) (fun _ => v1_6_1_1) (by decide)
theorem v2_5_2_0 : Floor4 α 2 5 2 0 13 :=
  floor4_step 2 5 2 0 13 0 5 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_0) (fun _ => v2_5_1_0) (fun _ => floor_zero _) (fun _ => v1_6_2_0) (by decide)
theorem v2_6_0_1 : Floor4 α 2 6 0 1 13 :=
  floor4_step 2 6 0 1 13 0 5 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_1) (fun _ => floor_zero _) (fun _ => v2_6_0_0) (fun _ => v1_7_0_1) (by decide)
theorem v2_6_1_0 : Floor4 α 2 6 1 0 13 :=
  floor4_step 2 6 1 0 13 0 5 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_0) (fun _ => v2_6_0_0) (fun _ => floor_zero _) (fun _ => v1_7_1_0) (by decide)
theorem v2_7_0_0 : Floor4 α 2 7 0 0 13 :=
  floor4_step 2 7 0 0 13 0 5 0 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_8_0_0) (by decide)
theorem v3_3_0_2 : Floor4 α 3 3 0 2 7 :=
  floor4_step 3 3 0 2 7 0 2 0 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_2) (fun _ => floor_zero _) (fun _ => v3_3_0_1) (fun _ => v2_4_0_2) (by decide)
theorem v3_3_1_1 : Floor4 α 3 3 1 1 7 :=
  floor4_step 3 3 1 1 7 0 2 2 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_1) (fun _ => v3_3_0_1) (fun _ => v3_3_1_0) (fun _ => v2_4_1_1) (by decide)
theorem v3_3_2_0 : Floor4 α 3 3 2 0 7 :=
  floor4_step 3 3 2 0 7 0 2 2 0 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_0) (fun _ => v3_3_1_0) (fun _ => floor_zero _) (fun _ => v2_4_2_0) (by decide)
theorem v3_4_0_1 : Floor4 α 3 4 0 1 7 :=
  floor4_step 3 4 0 1 7 0 2 0 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_1) (fun _ => floor_zero _) (fun _ => v3_4_0_0) (fun _ => v2_5_0_1) (by decide)
theorem v3_4_1_0 : Floor4 α 3 4 1 0 7 :=
  floor4_step 3 4 1 0 7 0 2 2 0 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_0) (fun _ => v3_4_0_0) (fun _ => floor_zero _) (fun _ => v2_5_1_0) (by decide)
theorem v3_5_0_0 : Floor4 α 3 5 0 0 7 :=
  floor4_step 3 5 0 0 7 0 2 0 0 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_6_0_0) (by decide)
theorem v4_2_0_1 : Floor4 α 4 2 0 1 4 :=
  floor4_base 4 2 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v4_2_1_0 : Floor4 α 4 2 1 0 4 :=
  floor4_base 4 2 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v4_3_0_0 : Floor4 α 4 3 0 0 4 :=
  floor4_base 4 3 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
