import SevenMixedTable25M11
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_1_0_11 : Floor4 α 0 1 0 11 45 :=
  floor4_step 0 1 0 11 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_11) (fun _ => floor_zero _) (fun _ => v0_1_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_10 : Floor4 α 0 1 1 10 26 :=
  floor4_step 0 1 1 10 26 0 14 26 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_10) (fun _ => v0_1_0_10) (fun _ => v0_1_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_7 : Floor4 α 0 1 4 7 19 :=
  floor4_step 0 1 4 7 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_7) (fun _ => v0_1_3_7) (fun _ => v0_1_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_6 : Floor4 α 0 1 5 6 19 :=
  floor4_step 0 1 5 6 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_6) (fun _ => v0_1_4_6) (fun _ => v0_1_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_5 : Floor4 α 0 1 6 5 19 :=
  floor4_step 0 1 6 5 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_5) (fun _ => v0_1_5_5) (fun _ => v0_1_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_4 : Floor4 α 0 1 7 4 19 :=
  floor4_step 0 1 7 4 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_4) (fun _ => v0_1_6_4) (fun _ => v0_1_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_1 : Floor4 α 0 1 10 1 26 :=
  floor4_step 0 1 10 1 26 0 14 14 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_1) (fun _ => v0_1_9_1) (fun _ => v0_1_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_0 : Floor4 α 0 1 11 0 45 :=
  floor4_step 0 1 11 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_0) (fun _ => v0_1_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_10 : Floor4 α 0 2 0 10 45 :=
  floor4_step 0 2 0 10 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_10) (fun _ => floor_zero _) (fun _ => v0_2_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_9 : Floor4 α 0 2 1 9 26 :=
  floor4_step 0 2 1 9 26 0 14 26 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_9) (fun _ => v0_2_0_9) (fun _ => v0_2_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_8 : Floor4 α 0 2 2 8 22 :=
  floor4_step 0 2 2 8 22 0 12 14 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_8) (fun _ => v0_2_1_8) (fun _ => v0_2_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_7 : Floor4 α 0 2 3 7 20 :=
  floor4_step 0 2 3 7 20 0 11 12 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_7) (fun _ => v0_2_2_7) (fun _ => v0_2_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_6 : Floor4 α 0 2 4 6 19 :=
  floor4_step 0 2 4 6 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_6) (fun _ => v0_2_3_6) (fun _ => v0_2_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_5 : Floor4 α 0 2 5 5 19 :=
  floor4_step 0 2 5 5 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_5) (fun _ => v0_2_4_5) (fun _ => v0_2_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_4 : Floor4 α 0 2 6 4 19 :=
  floor4_step 0 2 6 4 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_4) (fun _ => v0_2_5_4) (fun _ => v0_2_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_3 : Floor4 α 0 2 7 3 20 :=
  floor4_step 0 2 7 3 20 0 11 11 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_3) (fun _ => v0_2_6_3) (fun _ => v0_2_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_2 : Floor4 α 0 2 8 2 22 :=
  floor4_step 0 2 8 2 22 0 12 12 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_2) (fun _ => v0_2_7_2) (fun _ => v0_2_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_1 : Floor4 α 0 2 9 1 26 :=
  floor4_step 0 2 9 1 26 0 14 14 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_1) (fun _ => v0_2_8_1) (fun _ => v0_2_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_0 : Floor4 α 0 2 10 0 45 :=
  floor4_step 0 2 10 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_0) (fun _ => v0_2_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_9 : Floor4 α 0 3 0 9 45 :=
  floor4_step 0 3 0 9 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_9) (fun _ => floor_zero _) (fun _ => v0_3_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_8 : Floor4 α 0 3 1 8 26 :=
  floor4_step 0 3 1 8 26 0 14 26 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_8) (fun _ => v0_3_0_8) (fun _ => v0_3_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_7 : Floor4 α 0 3 2 7 22 :=
  floor4_step 0 3 2 7 22 0 12 14 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_7) (fun _ => v0_3_1_7) (fun _ => v0_3_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_6 : Floor4 α 0 3 3 6 20 :=
  floor4_step 0 3 3 6 20 0 11 12 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_6) (fun _ => v0_3_2_6) (fun _ => v0_3_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_5 : Floor4 α 0 3 4 5 19 :=
  floor4_step 0 3 4 5 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_5) (fun _ => v0_3_3_5) (fun _ => v0_3_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_4 : Floor4 α 0 3 5 4 19 :=
  floor4_step 0 3 5 4 19 0 11 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_4) (fun _ => v0_3_4_4) (fun _ => v0_3_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_3 : Floor4 α 0 3 6 3 20 :=
  floor4_step 0 3 6 3 20 0 11 11 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_3) (fun _ => v0_3_5_3) (fun _ => v0_3_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_2 : Floor4 α 0 3 7 2 22 :=
  floor4_step 0 3 7 2 22 0 12 12 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_2) (fun _ => v0_3_6_2) (fun _ => v0_3_7_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_1 : Floor4 α 0 3 8 1 26 :=
  floor4_step 0 3 8 1 26 0 14 14 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_1) (fun _ => v0_3_7_1) (fun _ => v0_3_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_0 : Floor4 α 0 3 9 0 45 :=
  floor4_step 0 3 9 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_0) (fun _ => v0_3_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_8 : Floor4 α 0 4 0 8 45 :=
  floor4_step 0 4 0 8 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_8) (fun _ => floor_zero _) (fun _ => v0_4_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_7 : Floor4 α 0 4 1 7 27 :=
  floor4_step 0 4 1 7 27 0 14 26 15 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_7) (fun _ => v0_4_0_7) (fun _ => v0_4_1_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_6 : Floor4 α 0 4 2 6 24 :=
  floor4_step 0 4 2 6 24 0 12 15 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_6) (fun _ => v0_4_1_6) (fun _ => v0_4_2_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_5 : Floor4 α 0 4 3 5 23 :=
  floor4_step 0 4 3 5 23 0 11 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_5) (fun _ => v0_4_2_5) (fun _ => v0_4_3_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_4 : Floor4 α 0 4 4 4 23 :=
  floor4_step 0 4 4 4 23 0 11 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_4) (fun _ => v0_4_3_4) (fun _ => v0_4_4_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_3 : Floor4 α 0 4 5 3 23 :=
  floor4_step 0 4 5 3 23 0 11 14 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_3) (fun _ => v0_4_4_3) (fun _ => v0_4_5_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_2 : Floor4 α 0 4 6 2 24 :=
  floor4_step 0 4 6 2 24 0 12 14 15 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_2) (fun _ => v0_4_5_2) (fun _ => v0_4_6_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_1 : Floor4 α 0 4 7 1 27 :=
  floor4_step 0 4 7 1 27 0 14 15 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_1) (fun _ => v0_4_6_1) (fun _ => v0_4_7_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_0 : Floor4 α 0 4 8 0 45 :=
  floor4_step 0 4 8 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_0) (fun _ => v0_4_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_7 : Floor4 α 0 5 0 7 45 :=
  floor4_step 0 5 0 7 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_7) (fun _ => floor_zero _) (fun _ => v0_5_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_6 : Floor4 α 0 5 1 6 31 :=
  floor4_step 0 5 1 6 31 0 15 26 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_6) (fun _ => v0_5_0_6) (fun _ => v0_5_1_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_5 : Floor4 α 0 5 2 5 29 :=
  floor4_step 0 5 2 5 29 0 14 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_5) (fun _ => v0_5_1_5) (fun _ => v0_5_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_4 : Floor4 α 0 5 3 4 30 :=
  floor4_step 0 5 3 4 30 0 14 19 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_4) (fun _ => v0_5_2_4) (fun _ => v0_5_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_3 : Floor4 α 0 5 4 3 30 :=
  floor4_step 0 5 4 3 30 0 14 20 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_3) (fun _ => v0_5_3_3) (fun _ => v0_5_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_2 : Floor4 α 0 5 5 2 29 :=
  floor4_step 0 5 5 2 29 0 14 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_2) (fun _ => v0_5_4_2) (fun _ => v0_5_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_1 : Floor4 α 0 5 6 1 31 :=
  floor4_step 0 5 6 1 31 0 15 19 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_1) (fun _ => v0_5_5_1) (fun _ => v0_5_6_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_0 : Floor4 α 0 5 7 0 45 :=
  floor4_step 0 5 7 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_0) (fun _ => v0_5_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_6 : Floor4 α 0 6 0 6 45 :=
  floor4_step 0 6 0 6 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_6) (fun _ => floor_zero _) (fun _ => v0_6_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_5 : Floor4 α 0 6 1 5 36 :=
  floor4_step 0 6 1 5 36 0 19 26 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_5) (fun _ => v0_6_0_5) (fun _ => v0_6_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_4 : Floor4 α 0 6 2 4 37 :=
  floor4_step 0 6 2 4 37 0 19 22 24 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_4) (fun _ => v0_6_1_4) (fun _ => v0_6_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_3 : Floor4 α 0 6 3 3 38 :=
  floor4_step 0 6 3 3 38 0 20 24 24 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_3) (fun _ => v0_6_2_3) (fun _ => v0_6_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_2 : Floor4 α 0 6 4 2 37 :=
  floor4_step 0 6 4 2 37 0 19 24 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_2) (fun _ => v0_6_3_2) (fun _ => v0_6_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_1 : Floor4 α 0 6 5 1 36 :=
  floor4_step 0 6 5 1 36 0 19 22 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_1) (fun _ => v0_6_4_1) (fun _ => v0_6_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_0 : Floor4 α 0 6 6 0 45 :=
  floor4_step 0 6 6 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_0) (fun _ => v0_6_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_5 : Floor4 α 0 7 0 5 45 :=
  floor4_step 0 7 0 5 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_5) (fun _ => floor_zero _) (fun _ => v0_7_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_4 : Floor4 α 0 7 1 4 40 :=
  floor4_step 0 7 1 4 40 0 22 26 25 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_4) (fun _ => v0_7_0_4) (fun _ => v0_7_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_3 : Floor4 α 0 7 2 3 43 :=
  floor4_step 0 7 2 3 43 0 24 25 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_3) (fun _ => v0_7_1_3) (fun _ => v0_7_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_2 : Floor4 α 0 7 3 2 43 :=
  floor4_step 0 7 3 2 43 0 24 26 25 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_2) (fun _ => v0_7_2_2) (fun _ => v0_7_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_1 : Floor4 α 0 7 4 1 40 :=
  floor4_step 0 7 4 1 40 0 22 25 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_1) (fun _ => v0_7_3_1) (fun _ => v0_7_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_0 : Floor4 α 0 7 5 0 45 :=
  floor4_step 0 7 5 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_0) (fun _ => v0_7_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_4 : Floor4 α 0 8 0 4 45 :=
  floor4_step 0 8 0 4 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_4) (fun _ => floor_zero _) (fun _ => v0_8_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_3 : Floor4 α 0 8 1 3 44 :=
  floor4_step 0 8 1 3 44 0 25 26 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_3) (fun _ => v0_8_0_3) (fun _ => v0_8_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_2 : Floor4 α 0 8 2 2 45 :=
  floor4_step 0 8 2 2 45 0 26 26 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_2) (fun _ => v0_8_1_2) (fun _ => v0_8_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_1 : Floor4 α 0 8 3 1 44 :=
  floor4_step 0 8 3 1 44 0 25 26 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_1) (fun _ => v0_8_2_1) (fun _ => v0_8_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_0 : Floor4 α 0 8 4 0 45 :=
  floor4_step 0 8 4 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_0) (fun _ => v0_8_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_3 : Floor4 α 0 9 0 3 45 :=
  floor4_step 0 9 0 3 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_3) (fun _ => floor_zero _) (fun _ => v0_9_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_2 : Floor4 α 0 9 1 2 45 :=
  floor4_step 0 9 1 2 45 0 26 26 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_2) (fun _ => v0_9_0_2) (fun _ => v0_9_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_9_2_1 : Floor4 α 0 9 2 1 45 :=
  floor4_step 0 9 2 1 45 0 26 26 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_2_1) (fun _ => v0_9_1_1) (fun _ => v0_9_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_3_0 : Floor4 α 0 9 3 0 45 :=
  floor4_step 0 9 3 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_3_0) (fun _ => v0_9_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_10_0_2 : Floor4 α 0 10 0 2 45 :=
  floor4_step 0 10 0 2 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_2) (fun _ => floor_zero _) (fun _ => v0_10_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_10_1_1 : Floor4 α 0 10 1 1 45 :=
  floor4_step 0 10 1 1 45 0 26 26 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_1_1) (fun _ => v0_10_0_1) (fun _ => v0_10_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_10_2_0 : Floor4 α 0 10 2 0 45 :=
  floor4_step 0 10 2 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_2_0) (fun _ => v0_10_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_11_0_1 : Floor4 α 0 11 0 1 45 :=
  floor4_step 0 11 0 1 45 0 26 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_0_1) (fun _ => floor_zero _) (fun _ => v0_11_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_11_1_0 : Floor4 α 0 11 1 0 45 :=
  floor4_step 0 11 1 0 45 0 26 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_1_0) (fun _ => v0_11_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_2_0_8 : Floor4 α 1 2 0 8 36 :=
  floor4_step 1 2 0 8 36 14 20 0 20 0 (by decide)
    (fun _ => v0_2_0_8) (fun _ => v1_1_0_8) (fun _ => floor_zero _) (fun _ => v1_2_0_7) (fun _ => floor_zero _) (by decide)
theorem v1_2_1_7 : Floor4 α 1 2 1 7 20 :=
  floor4_step 1 2 1 7 20 7 10 20 10 0 (by decide)
    (fun _ => v0_2_1_7) (fun _ => v1_1_1_7) (fun _ => v1_2_0_7) (fun _ => v1_2_1_6) (fun _ => floor_zero _) (by decide)
theorem v1_2_2_6 : Floor4 α 1 2 2 6 16 :=
  floor4_step 1 2 2 6 16 0 7 10 8 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_6) (fun _ => v1_2_1_6) (fun _ => v1_2_2_5) (fun _ => v0_3_2_6) (by decide)
theorem v1_2_3_5 : Floor4 α 1 2 3 5 15 :=
  floor4_step 1 2 3 5 15 0 7 8 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_5) (fun _ => v1_2_2_5) (fun _ => v1_2_3_4) (fun _ => v0_3_3_5) (by decide)
theorem v1_2_4_4 : Floor4 α 1 2 4 4 15 :=
  floor4_step 1 2 4 4 15 0 7 8 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_4) (fun _ => v1_2_3_4) (fun _ => v1_2_4_3) (fun _ => v0_3_4_4) (by decide)
theorem v1_2_5_3 : Floor4 α 1 2 5 3 15 :=
  floor4_step 1 2 5 3 15 0 7 8 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_3) (fun _ => v1_2_4_3) (fun _ => v1_2_5_2) (fun _ => v0_3_5_3) (by decide)
theorem v1_2_6_2 : Floor4 α 1 2 6 2 16 :=
  floor4_step 1 2 6 2 16 0 7 8 10 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_2) (fun _ => v1_2_5_2) (fun _ => v1_2_6_1) (fun _ => v0_3_6_2) (by decide)
theorem v1_2_7_1 : Floor4 α 1 2 7 1 20 :=
  floor4_step 1 2 7 1 20 7 10 10 20 0 (by decide)
    (fun _ => v0_2_7_1) (fun _ => v1_1_7_1) (fun _ => v1_2_6_1) (fun _ => v1_2_7_0) (fun _ => floor_zero _) (by decide)
theorem v1_2_8_0 : Floor4 α 1 2 8 0 36 :=
  floor4_step 1 2 8 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_2_8_0) (fun _ => v1_1_8_0) (fun _ => v1_2_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_3_0_7 : Floor4 α 1 3 0 7 36 :=
  floor4_step 1 3 0 7 36 14 20 0 20 0 (by decide)
    (fun _ => v0_3_0_7) (fun _ => v1_2_0_7) (fun _ => floor_zero _) (fun _ => v1_3_0_6) (fun _ => floor_zero _) (by decide)
theorem v1_3_1_6 : Floor4 α 1 3 1 6 21 :=
  floor4_step 1 3 1 6 21 7 10 20 11 0 (by decide)
    (fun _ => v0_3_1_6) (fun _ => v1_2_1_6) (fun _ => v1_3_0_6) (fun _ => v1_3_1_5) (fun _ => floor_zero _) (by decide)
theorem v1_3_2_5 : Floor4 α 1 3 2 5 19 :=
  floor4_step 1 3 2 5 19 0 8 11 11 14 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_2_5) (fun _ => v1_3_1_5) (fun _ => v1_3_2_4) (fun _ => v0_4_2_5) (by decide)
theorem v1_3_3_4 : Floor4 α 1 3 3 4 19 :=
  floor4_step 1 3 3 4 19 6 8 11 12 0 (by decide)
    (fun _ => v0_3_3_4) (fun _ => v1_2_3_4) (fun _ => v1_3_2_4) (fun _ => v1_3_3_3) (fun _ => floor_zero _) (by decide)
theorem v1_3_4_3 : Floor4 α 1 3 4 3 19 :=
  floor4_step 1 3 4 3 19 6 8 12 11 0 (by decide)
    (fun _ => v0_3_4_3) (fun _ => v1_2_4_3) (fun _ => v1_3_3_3) (fun _ => v1_3_4_2) (fun _ => floor_zero _) (by decide)
theorem v1_3_5_2 : Floor4 α 1 3 5 2 19 :=
  floor4_step 1 3 5 2 19 0 8 11 11 14 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_2) (fun _ => v1_3_4_2) (fun _ => v1_3_5_1) (fun _ => v0_4_5_2) (by decide)
theorem v1_3_6_1 : Floor4 α 1 3 6 1 21 :=
  floor4_step 1 3 6 1 21 7 10 11 20 0 (by decide)
    (fun _ => v0_3_6_1) (fun _ => v1_2_6_1) (fun _ => v1_3_5_1) (fun _ => v1_3_6_0) (fun _ => floor_zero _) (by decide)
theorem v1_3_7_0 : Floor4 α 1 3 7 0 36 :=
  floor4_step 1 3 7 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_3_7_0) (fun _ => v1_2_7_0) (fun _ => v1_3_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_4_0_6 : Floor4 α 1 4 0 6 36 :=
  floor4_step 1 4 0 6 36 14 20 0 20 0 (by decide)
    (fun _ => v0_4_0_6) (fun _ => v1_3_0_6) (fun _ => floor_zero _) (fun _ => v1_4_0_5) (fun _ => floor_zero _) (by decide)
theorem v1_4_1_5 : Floor4 α 1 4 1 5 25 :=
  floor4_step 1 4 1 5 25 0 11 20 14 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_5) (fun _ => v1_4_0_5) (fun _ => v1_4_1_4) (fun _ => v0_5_1_5) (by decide)
theorem v1_4_2_4 : Floor4 α 1 4 2 4 26 :=
  floor4_step 1 4 2 4 26 0 11 14 17 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_4) (fun _ => v1_4_1_4) (fun _ => v1_4_2_3) (fun _ => v0_5_2_4) (by decide)
theorem v1_4_3_3 : Floor4 α 1 4 3 3 28 :=
  floor4_step 1 4 3 3 28 0 12 17 17 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_3) (fun _ => v1_4_2_3) (fun _ => v1_4_3_2) (fun _ => v0_5_3_3) (by decide)
theorem v1_4_4_2 : Floor4 α 1 4 4 2 26 :=
  floor4_step 1 4 4 2 26 0 11 17 14 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_2) (fun _ => v1_4_3_2) (fun _ => v1_4_4_1) (fun _ => v0_5_4_2) (by decide)
theorem v1_4_5_1 : Floor4 α 1 4 5 1 25 :=
  floor4_step 1 4 5 1 25 0 11 14 20 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_1) (fun _ => v1_4_4_1) (fun _ => v1_4_5_0) (fun _ => v0_5_5_1) (by decide)
theorem v1_4_6_0 : Floor4 α 1 4 6 0 36 :=
  floor4_step 1 4 6 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_4_6_0) (fun _ => v1_3_6_0) (fun _ => v1_4_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_5 : Floor4 α 1 5 0 5 36 :=
  floor4_step 1 5 0 5 36 14 20 0 20 0 (by decide)
    (fun _ => v0_5_0_5) (fun _ => v1_4_0_5) (fun _ => floor_zero _) (fun _ => v1_5_0_4) (fun _ => floor_zero _) (by decide)
theorem v1_5_1_4 : Floor4 α 1 5 1 4 30 :=
  floor4_step 1 5 1 4 30 0 14 20 18 22 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_4) (fun _ => v1_5_0_4) (fun _ => v1_5_1_3) (fun _ => v0_6_1_4) (by decide)
theorem v1_5_2_3 : Floor4 α 1 5 2 3 33 :=
  floor4_step 1 5 2 3 33 12 17 18 20 0 (by decide)
    (fun _ => v0_5_2_3) (fun _ => v1_4_2_3) (fun _ => v1_5_1_3) (fun _ => v1_5_2_2) (fun _ => floor_zero _) (by decide)
theorem v1_5_3_2 : Floor4 α 1 5 3 2 33 :=
  floor4_step 1 5 3 2 33 12 17 20 18 0 (by decide)
    (fun _ => v0_5_3_2) (fun _ => v1_4_3_2) (fun _ => v1_5_2_2) (fun _ => v1_5_3_1) (fun _ => floor_zero _) (by decide)
theorem v1_5_4_1 : Floor4 α 1 5 4 1 30 :=
  floor4_step 1 5 4 1 30 0 14 18 20 22 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_1) (fun _ => v1_5_3_1) (fun _ => v1_5_4_0) (fun _ => v0_6_4_1) (by decide)
theorem v1_5_5_0 : Floor4 α 1 5 5 0 36 :=
  floor4_step 1 5 5 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_5_5_0) (fun _ => v1_4_5_0) (fun _ => v1_5_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_6_0_4 : Floor4 α 1 6 0 4 36 :=
  floor4_step 1 6 0 4 36 14 20 0 20 0 (by decide)
    (fun _ => v0_6_0_4) (fun _ => v1_5_0_4) (fun _ => floor_zero _) (fun _ => v1_6_0_3) (fun _ => floor_zero _) (by decide)
theorem v1_6_1_3 : Floor4 α 1 6 1 3 34 :=
  floor4_step 1 6 1 3 34 13 18 20 20 0 (by decide)
    (fun _ => v0_6_1_3) (fun _ => v1_5_1_3) (fun _ => v1_6_0_3) (fun _ => v1_6_1_2) (fun _ => floor_zero _) (by decide)
theorem v1_6_2_2 : Floor4 α 1 6 2 2 36 :=
  floor4_step 1 6 2 2 36 14 20 20 20 0 (by decide)
    (fun _ => v0_6_2_2) (fun _ => v1_5_2_2) (fun _ => v1_6_1_2) (fun _ => v1_6_2_1) (fun _ => floor_zero _) (by decide)
theorem v1_6_3_1 : Floor4 α 1 6 3 1 34 :=
  floor4_step 1 6 3 1 34 13 18 20 20 0 (by decide)
    (fun _ => v0_6_3_1) (fun _ => v1_5_3_1) (fun _ => v1_6_2_1) (fun _ => v1_6_3_0) (fun _ => floor_zero _) (by decide)
theorem v1_6_4_0 : Floor4 α 1 6 4 0 36 :=
  floor4_step 1 6 4 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_6_4_0) (fun _ => v1_5_4_0) (fun _ => v1_6_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_7_0_3 : Floor4 α 1 7 0 3 36 :=
  floor4_step 1 7 0 3 36 14 20 0 20 0 (by decide)
    (fun _ => v0_7_0_3) (fun _ => v1_6_0_3) (fun _ => floor_zero _) (fun _ => v1_7_0_2) (fun _ => floor_zero _) (by decide)
theorem v1_7_1_2 : Floor4 α 1 7 1 2 36 :=
  floor4_step 1 7 1 2 36 14 20 20 20 0 (by decide)
    (fun _ => v0_7_1_2) (fun _ => v1_6_1_2) (fun _ => v1_7_0_2) (fun _ => v1_7_1_1) (fun _ => floor_zero _) (by decide)
theorem v1_7_2_1 : Floor4 α 1 7 2 1 36 :=
  floor4_step 1 7 2 1 36 14 20 20 20 0 (by decide)
    (fun _ => v0_7_2_1) (fun _ => v1_6_2_1) (fun _ => v1_7_1_1) (fun _ => v1_7_2_0) (fun _ => floor_zero _) (by decide)
theorem v1_7_3_0 : Floor4 α 1 7 3 0 36 :=
  floor4_step 1 7 3 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_7_3_0) (fun _ => v1_6_3_0) (fun _ => v1_7_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_8_0_2 : Floor4 α 1 8 0 2 36 :=
  floor4_step 1 8 0 2 36 14 20 0 20 0 (by decide)
    (fun _ => v0_8_0_2) (fun _ => v1_7_0_2) (fun _ => floor_zero _) (fun _ => v1_8_0_1) (fun _ => floor_zero _) (by decide)
theorem v1_8_1_1 : Floor4 α 1 8 1 1 36 :=
  floor4_step 1 8 1 1 36 14 20 20 20 0 (by decide)
    (fun _ => v0_8_1_1) (fun _ => v1_7_1_1) (fun _ => v1_8_0_1) (fun _ => v1_8_1_0) (fun _ => floor_zero _) (by decide)
theorem v1_8_2_0 : Floor4 α 1 8 2 0 36 :=
  floor4_step 1 8 2 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_8_2_0) (fun _ => v1_7_2_0) (fun _ => v1_8_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_9_0_1 : Floor4 α 1 9 0 1 36 :=
  floor4_step 1 9 0 1 36 14 20 0 20 0 (by decide)
    (fun _ => v0_9_0_1) (fun _ => v1_8_0_1) (fun _ => floor_zero _) (fun _ => v1_9_0_0) (fun _ => floor_zero _) (by decide)
theorem v1_9_1_0 : Floor4 α 1 9 1 0 36 :=
  floor4_step 1 9 1 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_9_1_0) (fun _ => v1_8_1_0) (fun _ => v1_9_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_10_0_0 : Floor4 α 1 10 0 0 36 :=
  floor4_step 1 10 0 0 36 14 20 0 0 0 (by decide)
    (fun _ => v0_10_0_0) (fun _ => v1_9_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_2_0_6 : Floor4 α 2 2 0 6 27 :=
  floor4_step 2 2 0 6 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_6) (fun _ => floor_zero _) (fun _ => v2_2_0_5) (fun _ => v1_3_0_6) (by decide)
theorem v2_2_1_5 : Floor4 α 2 2 1 5 15 :=
  floor4_step 2 2 1 5 15 0 5 13 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_5) (fun _ => v2_2_0_5) (fun _ => v2_2_1_4) (fun _ => v1_3_1_5) (by decide)
theorem v2_2_2_4 : Floor4 α 2 2 2 4 16 :=
  floor4_step 2 2 2 4 16 0 6 7 10 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_4) (fun _ => v2_2_1_4) (fun _ => v2_2_2_3) (fun _ => v1_3_2_4) (by decide)
theorem v2_2_3_3 : Floor4 α 2 2 3 3 18 :=
  floor4_step 2 2 3 3 18 0 6 10 10 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_3) (fun _ => v2_2_2_3) (fun _ => v2_2_3_2) (fun _ => v1_3_3_3) (by decide)
theorem v2_2_4_2 : Floor4 α 2 2 4 2 16 :=
  floor4_step 2 2 4 2 16 0 6 10 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_2) (fun _ => v2_2_3_2) (fun _ => v2_2_4_1) (fun _ => v1_3_4_2) (by decide)
theorem v2_2_5_1 : Floor4 α 2 2 5 1 15 :=
  floor4_step 2 2 5 1 15 0 5 7 13 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_1) (fun _ => v2_2_4_1) (fun _ => v2_2_5_0) (fun _ => v1_3_5_1) (by decide)
theorem v2_2_6_0 : Floor4 α 2 2 6 0 27 :=
  floor4_step 2 2 6 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_0) (fun _ => v2_2_5_0) (fun _ => floor_zero _) (fun _ => v1_3_6_0) (by decide)
theorem v2_3_0_5 : Floor4 α 2 3 0 5 27 :=
  floor4_step 2 3 0 5 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_5) (fun _ => floor_zero _) (fun _ => v2_3_0_4) (fun _ => v1_4_0_5) (by decide)
theorem v2_3_1_4 : Floor4 α 2 3 1 4 20 :=
  floor4_step 2 3 1 4 20 0 7 13 11 14 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_4) (fun _ => v2_3_0_4) (fun _ => v2_3_1_3) (fun _ => v1_4_1_4) (by decide)
theorem v2_3_2_3 : Floor4 α 2 3 2 3 23 :=
  floor4_step 2 3 2 3 23 0 10 11 13 17 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_3) (fun _ => v2_3_1_3) (fun _ => v2_3_2_2) (fun _ => v1_4_2_3) (by decide)
theorem v2_3_3_2 : Floor4 α 2 3 3 2 23 :=
  floor4_step 2 3 3 2 23 0 10 13 11 17 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_2) (fun _ => v2_3_2_2) (fun _ => v2_3_3_1) (fun _ => v1_4_3_2) (by decide)
theorem v2_3_4_1 : Floor4 α 2 3 4 1 20 :=
  floor4_step 2 3 4 1 20 0 7 11 13 14 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_1) (fun _ => v2_3_3_1) (fun _ => v2_3_4_0) (fun _ => v1_4_4_1) (by decide)
theorem v2_3_5_0 : Floor4 α 2 3 5 0 27 :=
  floor4_step 2 3 5 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_0) (fun _ => v2_3_4_0) (fun _ => floor_zero _) (fun _ => v1_4_5_0) (by decide)
theorem v2_4_0_4 : Floor4 α 2 4 0 4 27 :=
  floor4_step 2 4 0 4 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_4) (fun _ => floor_zero _) (fun _ => v2_4_0_3) (fun _ => v1_5_0_4) (by decide)
theorem v2_4_1_3 : Floor4 α 2 4 1 3 24 :=
  floor4_step 2 4 1 3 24 0 11 13 13 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_3) (fun _ => v2_4_0_3) (fun _ => v2_4_1_2) (fun _ => v1_5_1_3) (by decide)
theorem v2_4_2_2 : Floor4 α 2 4 2 2 27 :=
  floor4_step 2 4 2 2 27 0 13 13 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_2) (fun _ => v2_4_1_2) (fun _ => v2_4_2_1) (fun _ => v1_5_2_2) (by decide)
theorem v2_4_3_1 : Floor4 α 2 4 3 1 24 :=
  floor4_step 2 4 3 1 24 0 11 13 13 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_1) (fun _ => v2_4_2_1) (fun _ => v2_4_3_0) (fun _ => v1_5_3_1) (by decide)
theorem v2_4_4_0 : Floor4 α 2 4 4 0 27 :=
  floor4_step 2 4 4 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_0) (fun _ => v2_4_3_0) (fun _ => floor_zero _) (fun _ => v1_5_4_0) (by decide)
theorem v2_5_0_3 : Floor4 α 2 5 0 3 27 :=
  floor4_step 2 5 0 3 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_3) (fun _ => floor_zero _) (fun _ => v2_5_0_2) (fun _ => v1_6_0_3) (by decide)
theorem v2_5_1_2 : Floor4 α 2 5 1 2 27 :=
  floor4_step 2 5 1 2 27 0 13 13 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_2) (fun _ => v2_5_0_2) (fun _ => v2_5_1_1) (fun _ => v1_6_1_2) (by decide)
theorem v2_5_2_1 : Floor4 α 2 5 2 1 27 :=
  floor4_step 2 5 2 1 27 0 13 13 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_1) (fun _ => v2_5_1_1) (fun _ => v2_5_2_0) (fun _ => v1_6_2_1) (by decide)
theorem v2_5_3_0 : Floor4 α 2 5 3 0 27 :=
  floor4_step 2 5 3 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_0) (fun _ => v2_5_2_0) (fun _ => floor_zero _) (fun _ => v1_6_3_0) (by decide)
theorem v2_6_0_2 : Floor4 α 2 6 0 2 27 :=
  floor4_step 2 6 0 2 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_2) (fun _ => floor_zero _) (fun _ => v2_6_0_1) (fun _ => v1_7_0_2) (by decide)
theorem v2_6_1_1 : Floor4 α 2 6 1 1 27 :=
  floor4_step 2 6 1 1 27 0 13 13 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_1) (fun _ => v2_6_0_1) (fun _ => v2_6_1_0) (fun _ => v1_7_1_1) (by decide)
theorem v2_6_2_0 : Floor4 α 2 6 2 0 27 :=
  floor4_step 2 6 2 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_0) (fun _ => v2_6_1_0) (fun _ => floor_zero _) (fun _ => v1_7_2_0) (by decide)
theorem v2_7_0_1 : Floor4 α 2 7 0 1 27 :=
  floor4_step 2 7 0 1 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_1) (fun _ => floor_zero _) (fun _ => v2_7_0_0) (fun _ => v1_8_0_1) (by decide)
theorem v2_7_1_0 : Floor4 α 2 7 1 0 27 :=
  floor4_step 2 7 1 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_0) (fun _ => v2_7_0_0) (fun _ => floor_zero _) (fun _ => v1_8_1_0) (by decide)
theorem v2_8_0_0 : Floor4 α 2 8 0 0 27 :=
  floor4_step 2 8 0 0 27 0 13 0 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_9_0_0) (by decide)
theorem v3_2_0_4 : Floor4 α 3 2 0 4 18 :=
  floor4_step 3 2 0 4 18 0 7 0 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_4) (fun _ => floor_zero _) (fun _ => v3_2_0_3) (fun _ => v2_3_0_4) (by decide)
theorem v3_2_1_3 : Floor4 α 3 2 1 3 15 :=
  floor4_step 3 2 1 3 15 0 5 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_3) (fun _ => v3_2_0_3) (fun _ => v3_2_1_2) (fun _ => v2_3_1_3) (by decide)
theorem v3_2_2_2 : Floor4 α 3 2 2 2 18 :=
  floor4_step 3 2 2 2 18 0 7 7 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_2) (fun _ => v3_2_1_2) (fun _ => v3_2_2_1) (fun _ => v2_3_2_2) (by decide)
theorem v3_2_3_1 : Floor4 α 3 2 3 1 15 :=
  floor4_step 3 2 3 1 15 0 5 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_1) (fun _ => v3_2_2_1) (fun _ => v3_2_3_0) (fun _ => v2_3_3_1) (by decide)
theorem v3_2_4_0 : Floor4 α 3 2 4 0 18 :=
  floor4_step 3 2 4 0 18 0 7 7 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_0) (fun _ => v3_2_3_0) (fun _ => floor_zero _) (fun _ => v2_3_4_0) (by decide)
theorem v3_3_0_3 : Floor4 α 3 3 0 3 18 :=
  floor4_step 3 3 0 3 18 0 7 0 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_3) (fun _ => floor_zero _) (fun _ => v3_3_0_2) (fun _ => v2_4_0_3) (by decide)
theorem v3_3_1_2 : Floor4 α 3 3 1 2 18 :=
  floor4_step 3 3 1 2 18 0 7 7 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_2) (fun _ => v3_3_0_2) (fun _ => v3_3_1_1) (fun _ => v2_4_1_2) (by decide)
theorem v3_3_2_1 : Floor4 α 3 3 2 1 18 :=
  floor4_step 3 3 2 1 18 0 7 7 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_1) (fun _ => v3_3_1_1) (fun _ => v3_3_2_0) (fun _ => v2_4_2_1) (by decide)
theorem v3_3_3_0 : Floor4 α 3 3 3 0 18 :=
  floor4_step 3 3 3 0 18 0 7 7 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_0) (fun _ => v3_3_2_0) (fun _ => floor_zero _) (fun _ => v2_4_3_0) (by decide)
theorem v3_4_0_2 : Floor4 α 3 4 0 2 18 :=
  floor4_step 3 4 0 2 18 0 7 0 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_2) (fun _ => floor_zero _) (fun _ => v3_4_0_1) (fun _ => v2_5_0_2) (by decide)
theorem v3_4_1_1 : Floor4 α 3 4 1 1 18 :=
  floor4_step 3 4 1 1 18 0 7 7 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_1) (fun _ => v3_4_0_1) (fun _ => v3_4_1_0) (fun _ => v2_5_1_1) (by decide)
theorem v3_4_2_0 : Floor4 α 3 4 2 0 18 :=
  floor4_step 3 4 2 0 18 0 7 7 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_0) (fun _ => v3_4_1_0) (fun _ => floor_zero _) (fun _ => v2_5_2_0) (by decide)
theorem v3_5_0_1 : Floor4 α 3 5 0 1 18 :=
  floor4_step 3 5 0 1 18 0 7 0 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_1) (fun _ => floor_zero _) (fun _ => v3_5_0_0) (fun _ => v2_6_0_1) (by decide)
theorem v3_5_1_0 : Floor4 α 3 5 1 0 18 :=
  floor4_step 3 5 1 0 18 0 7 7 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_0) (fun _ => v3_5_0_0) (fun _ => floor_zero _) (fun _ => v2_6_1_0) (by decide)
theorem v3_6_0_0 : Floor4 α 3 6 0 0 18 :=
  floor4_step 3 6 0 0 18 0 7 0 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_7_0_0) (by decide)
theorem v4_2_0_2 : Floor4 α 4 2 0 2 11 :=
  floor4_step 4 2 0 2 11 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_2) (fun _ => floor_zero _) (fun _ => v4_2_0_1) (fun _ => v3_3_0_2) (by decide)
theorem v4_2_1_1 : Floor4 α 4 2 1 1 11 :=
  floor4_step 4 2 1 1 11 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_1) (fun _ => v4_2_0_1) (fun _ => v4_2_1_0) (fun _ => v3_3_1_1) (by decide)
theorem v4_2_2_0 : Floor4 α 4 2 2 0 11 :=
  floor4_step 4 2 2 0 11 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_0) (fun _ => v4_2_1_0) (fun _ => floor_zero _) (fun _ => v3_3_2_0) (by decide)
theorem v4_3_0_1 : Floor4 α 4 3 0 1 11 :=
  floor4_step 4 3 0 1 11 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_1) (fun _ => floor_zero _) (fun _ => v4_3_0_0) (fun _ => v3_4_0_1) (by decide)
theorem v4_3_1_0 : Floor4 α 4 3 1 0 11 :=
  floor4_step 4 3 1 0 11 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_0) (fun _ => v4_3_0_0) (fun _ => floor_zero _) (fun _ => v3_4_1_0) (by decide)
theorem v4_4_0_0 : Floor4 α 4 4 0 0 11 :=
  floor4_step 4 4 0 0 11 0 4 0 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_5_0_0) (by decide)
theorem v5_1_0_1 : Floor4 α 5 1 0 1 8 :=
  floor4_base 5 1 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v5_1_1_0 : Floor4 α 5 1 1 0 8 :=
  floor4_base 5 1 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v5_2_0_0 : Floor4 α 5 2 0 0 8 :=
  floor4_base 5 2 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
