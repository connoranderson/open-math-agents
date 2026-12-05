import SevenMixedTable25M12
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_1_0_12 : Floor4 α 0 1 0 12 74 :=
  floor4_step 0 1 0 12 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_12) (fun _ => floor_zero _) (fun _ => v0_1_0_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_11 : Floor4 α 0 1 1 11 45 :=
  floor4_step 0 1 1 11 45 0 26 45 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_11) (fun _ => v0_1_0_11) (fun _ => v0_1_1_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_10 : Floor4 α 0 1 2 10 37 :=
  floor4_step 0 1 2 10 37 0 22 26 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_10) (fun _ => v0_1_1_10) (fun _ => v0_1_2_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_9 : Floor4 α 0 1 3 9 34 :=
  floor4_step 0 1 3 9 34 0 20 22 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_9) (fun _ => v0_1_2_9) (fun _ => v0_1_3_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_8 : Floor4 α 0 1 4 8 32 :=
  floor4_step 0 1 4 8 32 0 19 20 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_8) (fun _ => v0_1_3_8) (fun _ => v0_1_4_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_7 : Floor4 α 0 1 5 7 31 :=
  floor4_step 0 1 5 7 31 0 19 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_7) (fun _ => v0_1_4_7) (fun _ => v0_1_5_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_6 : Floor4 α 0 1 6 6 31 :=
  floor4_step 0 1 6 6 31 0 19 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_6) (fun _ => v0_1_5_6) (fun _ => v0_1_6_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_5 : Floor4 α 0 1 7 5 31 :=
  floor4_step 0 1 7 5 31 0 19 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_5) (fun _ => v0_1_6_5) (fun _ => v0_1_7_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_4 : Floor4 α 0 1 8 4 32 :=
  floor4_step 0 1 8 4 32 0 19 19 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_4) (fun _ => v0_1_7_4) (fun _ => v0_1_8_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_3 : Floor4 α 0 1 9 3 34 :=
  floor4_step 0 1 9 3 34 0 20 20 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_3) (fun _ => v0_1_8_3) (fun _ => v0_1_9_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_2 : Floor4 α 0 1 10 2 37 :=
  floor4_step 0 1 10 2 37 0 22 22 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_2) (fun _ => v0_1_9_2) (fun _ => v0_1_10_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_1 : Floor4 α 0 1 11 1 45 :=
  floor4_step 0 1 11 1 45 0 26 26 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_1) (fun _ => v0_1_10_1) (fun _ => v0_1_11_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_0 : Floor4 α 0 1 12 0 74 :=
  floor4_step 0 1 12 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_0) (fun _ => v0_1_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_11 : Floor4 α 0 2 0 11 74 :=
  floor4_step 0 2 0 11 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_11) (fun _ => floor_zero _) (fun _ => v0_2_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_10 : Floor4 α 0 2 1 10 45 :=
  floor4_step 0 2 1 10 45 0 26 45 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_10) (fun _ => v0_2_0_10) (fun _ => v0_2_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_9 : Floor4 α 0 2 2 9 37 :=
  floor4_step 0 2 2 9 37 0 22 26 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_9) (fun _ => v0_2_1_9) (fun _ => v0_2_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_8 : Floor4 α 0 2 3 8 34 :=
  floor4_step 0 2 3 8 34 0 20 22 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_8) (fun _ => v0_2_2_8) (fun _ => v0_2_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_7 : Floor4 α 0 2 4 7 32 :=
  floor4_step 0 2 4 7 32 0 19 20 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_7) (fun _ => v0_2_3_7) (fun _ => v0_2_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_6 : Floor4 α 0 2 5 6 31 :=
  floor4_step 0 2 5 6 31 0 19 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_6) (fun _ => v0_2_4_6) (fun _ => v0_2_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_5 : Floor4 α 0 2 6 5 31 :=
  floor4_step 0 2 6 5 31 0 19 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_5) (fun _ => v0_2_5_5) (fun _ => v0_2_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_4 : Floor4 α 0 2 7 4 32 :=
  floor4_step 0 2 7 4 32 0 19 19 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_4) (fun _ => v0_2_6_4) (fun _ => v0_2_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_3 : Floor4 α 0 2 8 3 34 :=
  floor4_step 0 2 8 3 34 0 20 20 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_3) (fun _ => v0_2_7_3) (fun _ => v0_2_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_2 : Floor4 α 0 2 9 2 37 :=
  floor4_step 0 2 9 2 37 0 22 22 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_2) (fun _ => v0_2_8_2) (fun _ => v0_2_9_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_1 : Floor4 α 0 2 10 1 45 :=
  floor4_step 0 2 10 1 45 0 26 26 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_1) (fun _ => v0_2_9_1) (fun _ => v0_2_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_0 : Floor4 α 0 2 11 0 74 :=
  floor4_step 0 2 11 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_0) (fun _ => v0_2_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_10 : Floor4 α 0 3 0 10 74 :=
  floor4_step 0 3 0 10 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_10) (fun _ => floor_zero _) (fun _ => v0_3_0_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_9 : Floor4 α 0 3 1 9 45 :=
  floor4_step 0 3 1 9 45 0 26 45 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_9) (fun _ => v0_3_0_9) (fun _ => v0_3_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_8 : Floor4 α 0 3 2 8 37 :=
  floor4_step 0 3 2 8 37 0 22 26 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_8) (fun _ => v0_3_1_8) (fun _ => v0_3_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_7 : Floor4 α 0 3 3 7 34 :=
  floor4_step 0 3 3 7 34 0 20 22 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_7) (fun _ => v0_3_2_7) (fun _ => v0_3_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_6 : Floor4 α 0 3 4 6 32 :=
  floor4_step 0 3 4 6 32 0 19 20 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_6) (fun _ => v0_3_3_6) (fun _ => v0_3_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_5 : Floor4 α 0 3 5 5 31 :=
  floor4_step 0 3 5 5 31 0 19 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_5) (fun _ => v0_3_4_5) (fun _ => v0_3_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_4 : Floor4 α 0 3 6 4 32 :=
  floor4_step 0 3 6 4 32 0 19 19 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_4) (fun _ => v0_3_5_4) (fun _ => v0_3_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_3 : Floor4 α 0 3 7 3 34 :=
  floor4_step 0 3 7 3 34 0 20 20 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_3) (fun _ => v0_3_6_3) (fun _ => v0_3_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_2 : Floor4 α 0 3 8 2 37 :=
  floor4_step 0 3 8 2 37 0 22 22 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_2) (fun _ => v0_3_7_2) (fun _ => v0_3_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_1 : Floor4 α 0 3 9 1 45 :=
  floor4_step 0 3 9 1 45 0 26 26 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_1) (fun _ => v0_3_8_1) (fun _ => v0_3_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_0 : Floor4 α 0 3 10 0 74 :=
  floor4_step 0 3 10 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_0) (fun _ => v0_3_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_9 : Floor4 α 0 4 0 9 74 :=
  floor4_step 0 4 0 9 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_9) (fun _ => floor_zero _) (fun _ => v0_4_0_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_8 : Floor4 α 0 4 1 8 46 :=
  floor4_step 0 4 1 8 46 0 26 45 27 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_8) (fun _ => v0_4_0_8) (fun _ => v0_4_1_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_7 : Floor4 α 0 4 2 7 39 :=
  floor4_step 0 4 2 7 39 0 22 27 24 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_7) (fun _ => v0_4_1_7) (fun _ => v0_4_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_6 : Floor4 α 0 4 3 6 37 :=
  floor4_step 0 4 3 6 37 0 20 24 23 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_6) (fun _ => v0_4_2_6) (fun _ => v0_4_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_5 : Floor4 α 0 4 4 5 36 :=
  floor4_step 0 4 4 5 36 0 19 23 23 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_5) (fun _ => v0_4_3_5) (fun _ => v0_4_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_4 : Floor4 α 0 4 5 4 36 :=
  floor4_step 0 4 5 4 36 0 19 23 23 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_4) (fun _ => v0_4_4_4) (fun _ => v0_4_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_3 : Floor4 α 0 4 6 3 37 :=
  floor4_step 0 4 6 3 37 0 20 23 24 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_3) (fun _ => v0_4_5_3) (fun _ => v0_4_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_2 : Floor4 α 0 4 7 2 39 :=
  floor4_step 0 4 7 2 39 0 22 24 27 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_2) (fun _ => v0_4_6_2) (fun _ => v0_4_7_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_1 : Floor4 α 0 4 8 1 46 :=
  floor4_step 0 4 8 1 46 0 26 27 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_1) (fun _ => v0_4_7_1) (fun _ => v0_4_8_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_0 : Floor4 α 0 4 9 0 74 :=
  floor4_step 0 4 9 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_0) (fun _ => v0_4_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_8 : Floor4 α 0 5 0 8 74 :=
  floor4_step 0 5 0 8 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_8) (fun _ => floor_zero _) (fun _ => v0_5_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_7 : Floor4 α 0 5 1 7 50 :=
  floor4_step 0 5 1 7 50 0 27 45 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_7) (fun _ => v0_5_0_7) (fun _ => v0_5_1_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_6 : Floor4 α 0 5 2 6 45 :=
  floor4_step 0 5 2 6 45 0 24 31 29 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_6) (fun _ => v0_5_1_6) (fun _ => v0_5_2_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_5 : Floor4 α 0 5 3 5 44 :=
  floor4_step 0 5 3 5 44 0 23 29 30 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_5) (fun _ => v0_5_2_5) (fun _ => v0_5_3_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_4 : Floor4 α 0 5 4 4 45 :=
  floor4_step 0 5 4 4 45 0 23 30 30 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_4) (fun _ => v0_5_3_4) (fun _ => v0_5_4_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_3 : Floor4 α 0 5 5 3 44 :=
  floor4_step 0 5 5 3 44 0 23 30 29 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_3) (fun _ => v0_5_4_3) (fun _ => v0_5_5_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_2 : Floor4 α 0 5 6 2 45 :=
  floor4_step 0 5 6 2 45 0 24 29 31 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_2) (fun _ => v0_5_5_2) (fun _ => v0_5_6_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_1 : Floor4 α 0 5 7 1 50 :=
  floor4_step 0 5 7 1 50 0 27 31 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_1) (fun _ => v0_5_6_1) (fun _ => v0_5_7_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_0 : Floor4 α 0 5 8 0 74 :=
  floor4_step 0 5 8 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_0) (fun _ => v0_5_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_7 : Floor4 α 0 6 0 7 74 :=
  floor4_step 0 6 0 7 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_7) (fun _ => floor_zero _) (fun _ => v0_6_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_6 : Floor4 α 0 6 1 6 56 :=
  floor4_step 0 6 1 6 56 0 31 45 36 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_6) (fun _ => v0_6_0_6) (fun _ => v0_6_1_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_5 : Floor4 α 0 6 2 5 54 :=
  floor4_step 0 6 2 5 54 0 29 36 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_5) (fun _ => v0_6_1_5) (fun _ => v0_6_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_4 : Floor4 α 0 6 3 4 56 :=
  floor4_step 0 6 3 4 56 0 30 37 38 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_4) (fun _ => v0_6_2_4) (fun _ => v0_6_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_3 : Floor4 α 0 6 4 3 56 :=
  floor4_step 0 6 4 3 56 0 30 38 37 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_3) (fun _ => v0_6_3_3) (fun _ => v0_6_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_2 : Floor4 α 0 6 5 2 54 :=
  floor4_step 0 6 5 2 54 0 29 37 36 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_2) (fun _ => v0_6_4_2) (fun _ => v0_6_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_1 : Floor4 α 0 6 6 1 56 :=
  floor4_step 0 6 6 1 56 0 31 36 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_1) (fun _ => v0_6_5_1) (fun _ => v0_6_6_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_0 : Floor4 α 0 6 7 0 74 :=
  floor4_step 0 6 7 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_0) (fun _ => v0_6_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_6 : Floor4 α 0 7 0 6 74 :=
  floor4_step 0 7 0 6 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_6) (fun _ => floor_zero _) (fun _ => v0_7_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_5 : Floor4 α 0 7 1 5 63 :=
  floor4_step 0 7 1 5 63 0 36 45 40 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_5) (fun _ => v0_7_0_5) (fun _ => v0_7_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_4 : Floor4 α 0 7 2 4 64 :=
  floor4_step 0 7 2 4 64 0 37 40 43 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_4) (fun _ => v0_7_1_4) (fun _ => v0_7_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_3 : Floor4 α 0 7 3 3 66 :=
  floor4_step 0 7 3 3 66 0 38 43 43 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_3) (fun _ => v0_7_2_3) (fun _ => v0_7_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_4_2 : Floor4 α 0 7 4 2 64 :=
  floor4_step 0 7 4 2 64 0 37 43 40 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_4_2) (fun _ => v0_7_3_2) (fun _ => v0_7_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_5_1 : Floor4 α 0 7 5 1 63 :=
  floor4_step 0 7 5 1 63 0 36 40 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_5_1) (fun _ => v0_7_4_1) (fun _ => v0_7_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_6_0 : Floor4 α 0 7 6 0 74 :=
  floor4_step 0 7 6 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_6_0) (fun _ => v0_7_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_5 : Floor4 α 0 8 0 5 74 :=
  floor4_step 0 8 0 5 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_5) (fun _ => floor_zero _) (fun _ => v0_8_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_4 : Floor4 α 0 8 1 4 68 :=
  floor4_step 0 8 1 4 68 0 40 45 44 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_4) (fun _ => v0_8_0_4) (fun _ => v0_8_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_3 : Floor4 α 0 8 2 3 71 :=
  floor4_step 0 8 2 3 71 0 43 44 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_3) (fun _ => v0_8_1_3) (fun _ => v0_8_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_8_3_2 : Floor4 α 0 8 3 2 71 :=
  floor4_step 0 8 3 2 71 0 43 45 44 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_3_2) (fun _ => v0_8_2_2) (fun _ => v0_8_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_4_1 : Floor4 α 0 8 4 1 68 :=
  floor4_step 0 8 4 1 68 0 40 44 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_4_1) (fun _ => v0_8_3_1) (fun _ => v0_8_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_5_0 : Floor4 α 0 8 5 0 74 :=
  floor4_step 0 8 5 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_5_0) (fun _ => v0_8_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_4 : Floor4 α 0 9 0 4 74 :=
  floor4_step 0 9 0 4 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_4) (fun _ => floor_zero _) (fun _ => v0_9_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_3 : Floor4 α 0 9 1 3 72 :=
  floor4_step 0 9 1 3 72 0 44 45 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_3) (fun _ => v0_9_0_3) (fun _ => v0_9_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_9_2_2 : Floor4 α 0 9 2 2 74 :=
  floor4_step 0 9 2 2 74 0 45 45 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_2_2) (fun _ => v0_9_1_2) (fun _ => v0_9_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_9_3_1 : Floor4 α 0 9 3 1 72 :=
  floor4_step 0 9 3 1 72 0 44 45 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_3_1) (fun _ => v0_9_2_1) (fun _ => v0_9_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_4_0 : Floor4 α 0 9 4 0 74 :=
  floor4_step 0 9 4 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_4_0) (fun _ => v0_9_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_10_0_3 : Floor4 α 0 10 0 3 74 :=
  floor4_step 0 10 0 3 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_3) (fun _ => floor_zero _) (fun _ => v0_10_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_10_1_2 : Floor4 α 0 10 1 2 74 :=
  floor4_step 0 10 1 2 74 0 45 45 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_1_2) (fun _ => v0_10_0_2) (fun _ => v0_10_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_10_2_1 : Floor4 α 0 10 2 1 74 :=
  floor4_step 0 10 2 1 74 0 45 45 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_2_1) (fun _ => v0_10_1_1) (fun _ => v0_10_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_10_3_0 : Floor4 α 0 10 3 0 74 :=
  floor4_step 0 10 3 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_3_0) (fun _ => v0_10_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_11_0_2 : Floor4 α 0 11 0 2 74 :=
  floor4_step 0 11 0 2 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_0_2) (fun _ => floor_zero _) (fun _ => v0_11_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_11_1_1 : Floor4 α 0 11 1 1 74 :=
  floor4_step 0 11 1 1 74 0 45 45 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_1_1) (fun _ => v0_11_0_1) (fun _ => v0_11_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_11_2_0 : Floor4 α 0 11 2 0 74 :=
  floor4_step 0 11 2 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_2_0) (fun _ => v0_11_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_1_0_10 : Floor4 α 1 1 0 10 61 :=
  floor4_step 1 1 0 10 61 26 36 0 36 0 (by decide)
    (fun _ => v0_1_0_10) (fun _ => v1_0_0_10) (fun _ => floor_zero _) (fun _ => v1_1_0_9) (fun _ => floor_zero _) (by decide)
theorem v1_1_1_9 : Floor4 α 1 1 1 9 36 :=
  floor4_step 1 1 1 9 36 14 20 36 20 0 (by decide)
    (fun _ => v0_1_1_9) (fun _ => v1_0_1_9) (fun _ => v1_1_0_9) (fun _ => v1_1_1_8) (fun _ => floor_zero _) (by decide)
theorem v1_1_2_8 : Floor4 α 1 1 2 8 28 :=
  floor4_step 1 1 2 8 28 0 15 20 15 22 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_8) (fun _ => v1_1_1_8) (fun _ => v1_1_2_7) (fun _ => v0_2_2_8) (by decide)
theorem v1_1_3_7 : Floor4 α 1 1 3 7 25 :=
  floor4_step 1 1 3 7 25 0 14 15 14 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_7) (fun _ => v1_1_2_7) (fun _ => v1_1_3_6) (fun _ => v0_2_3_7) (by decide)
theorem v1_1_4_6 : Floor4 α 1 1 4 6 24 :=
  floor4_step 1 1 4 6 24 11 14 14 14 0 (by decide)
    (fun _ => v0_1_4_6) (fun _ => v1_0_4_6) (fun _ => v1_1_3_6) (fun _ => v1_1_4_5) (fun _ => floor_zero _) (by decide)
theorem v1_1_5_5 : Floor4 α 1 1 5 5 24 :=
  floor4_step 1 1 5 5 24 11 14 14 14 0 (by decide)
    (fun _ => v0_1_5_5) (fun _ => v1_0_5_5) (fun _ => v1_1_4_5) (fun _ => v1_1_5_4) (fun _ => floor_zero _) (by decide)
theorem v1_1_6_4 : Floor4 α 1 1 6 4 24 :=
  floor4_step 1 1 6 4 24 11 14 14 14 0 (by decide)
    (fun _ => v0_1_6_4) (fun _ => v1_0_6_4) (fun _ => v1_1_5_4) (fun _ => v1_1_6_3) (fun _ => floor_zero _) (by decide)
theorem v1_1_7_3 : Floor4 α 1 1 7 3 25 :=
  floor4_step 1 1 7 3 25 0 14 14 15 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_3) (fun _ => v1_1_6_3) (fun _ => v1_1_7_2) (fun _ => v0_2_7_3) (by decide)
theorem v1_1_8_2 : Floor4 α 1 1 8 2 28 :=
  floor4_step 1 1 8 2 28 0 15 15 20 22 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_8_2) (fun _ => v1_1_7_2) (fun _ => v1_1_8_1) (fun _ => v0_2_8_2) (by decide)
theorem v1_1_9_1 : Floor4 α 1 1 9 1 36 :=
  floor4_step 1 1 9 1 36 14 20 20 36 0 (by decide)
    (fun _ => v0_1_9_1) (fun _ => v1_0_9_1) (fun _ => v1_1_8_1) (fun _ => v1_1_9_0) (fun _ => floor_zero _) (by decide)
theorem v1_1_10_0 : Floor4 α 1 1 10 0 61 :=
  floor4_step 1 1 10 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_1_10_0) (fun _ => v1_0_10_0) (fun _ => v1_1_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_2_0_9 : Floor4 α 1 2 0 9 61 :=
  floor4_step 1 2 0 9 61 26 36 0 36 0 (by decide)
    (fun _ => v0_2_0_9) (fun _ => v1_1_0_9) (fun _ => floor_zero _) (fun _ => v1_2_0_8) (fun _ => floor_zero _) (by decide)
theorem v1_2_1_8 : Floor4 α 1 2 1 8 36 :=
  floor4_step 1 2 1 8 36 14 20 36 20 0 (by decide)
    (fun _ => v0_2_1_8) (fun _ => v1_1_1_8) (fun _ => v1_2_0_8) (fun _ => v1_2_1_7) (fun _ => floor_zero _) (by decide)
theorem v1_2_2_7 : Floor4 α 1 2 2 7 29 :=
  floor4_step 1 2 2 7 29 0 15 20 16 22 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_7) (fun _ => v1_2_1_7) (fun _ => v1_2_2_6) (fun _ => v0_3_2_7) (by decide)
theorem v1_2_3_6 : Floor4 α 1 2 3 6 26 :=
  floor4_step 1 2 3 6 26 11 14 16 15 0 (by decide)
    (fun _ => v0_2_3_6) (fun _ => v1_1_3_6) (fun _ => v1_2_2_6) (fun _ => v1_2_3_5) (fun _ => floor_zero _) (by decide)
theorem v1_2_4_5 : Floor4 α 1 2 4 5 26 :=
  floor4_step 1 2 4 5 26 0 14 15 15 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_5) (fun _ => v1_2_3_5) (fun _ => v1_2_4_4) (fun _ => v0_3_4_5) (by decide)
theorem v1_2_5_4 : Floor4 α 1 2 5 4 26 :=
  floor4_step 1 2 5 4 26 0 14 15 15 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_4) (fun _ => v1_2_4_4) (fun _ => v1_2_5_3) (fun _ => v0_3_5_4) (by decide)
theorem v1_2_6_3 : Floor4 α 1 2 6 3 26 :=
  floor4_step 1 2 6 3 26 11 14 15 16 0 (by decide)
    (fun _ => v0_2_6_3) (fun _ => v1_1_6_3) (fun _ => v1_2_5_3) (fun _ => v1_2_6_2) (fun _ => floor_zero _) (by decide)
theorem v1_2_7_2 : Floor4 α 1 2 7 2 29 :=
  floor4_step 1 2 7 2 29 0 15 16 20 22 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_7_2) (fun _ => v1_2_6_2) (fun _ => v1_2_7_1) (fun _ => v0_3_7_2) (by decide)
theorem v1_2_8_1 : Floor4 α 1 2 8 1 36 :=
  floor4_step 1 2 8 1 36 14 20 20 36 0 (by decide)
    (fun _ => v0_2_8_1) (fun _ => v1_1_8_1) (fun _ => v1_2_7_1) (fun _ => v1_2_8_0) (fun _ => floor_zero _) (by decide)
theorem v1_2_9_0 : Floor4 α 1 2 9 0 61 :=
  floor4_step 1 2 9 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_2_9_0) (fun _ => v1_1_9_0) (fun _ => v1_2_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_3_0_8 : Floor4 α 1 3 0 8 61 :=
  floor4_step 1 3 0 8 61 26 36 0 36 0 (by decide)
    (fun _ => v0_3_0_8) (fun _ => v1_2_0_8) (fun _ => floor_zero _) (fun _ => v1_3_0_7) (fun _ => floor_zero _) (by decide)
theorem v1_3_1_7 : Floor4 α 1 3 1 7 38 :=
  floor4_step 1 3 1 7 38 0 20 36 21 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_1_7) (fun _ => v1_3_0_7) (fun _ => v1_3_1_6) (fun _ => v0_4_1_7) (by decide)
theorem v1_3_2_6 : Floor4 α 1 3 2 6 32 :=
  floor4_step 1 3 2 6 32 0 16 21 19 24 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_2_6) (fun _ => v1_3_1_6) (fun _ => v1_3_2_5) (fun _ => v0_4_2_6) (by decide)
theorem v1_3_3_5 : Floor4 α 1 3 3 5 31 :=
  floor4_step 1 3 3 5 31 0 15 19 19 23 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_5) (fun _ => v1_3_2_5) (fun _ => v1_3_3_4) (fun _ => v0_4_3_5) (by decide)
theorem v1_3_4_4 : Floor4 α 1 3 4 4 31 :=
  floor4_step 1 3 4 4 31 0 15 19 19 23 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_4_4) (fun _ => v1_3_3_4) (fun _ => v1_3_4_3) (fun _ => v0_4_4_4) (by decide)
theorem v1_3_5_3 : Floor4 α 1 3 5 3 31 :=
  floor4_step 1 3 5 3 31 0 15 19 19 23 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_3) (fun _ => v1_3_4_3) (fun _ => v1_3_5_2) (fun _ => v0_4_5_3) (by decide)
theorem v1_3_6_2 : Floor4 α 1 3 6 2 32 :=
  floor4_step 1 3 6 2 32 0 16 19 21 24 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_6_2) (fun _ => v1_3_5_2) (fun _ => v1_3_6_1) (fun _ => v0_4_6_2) (by decide)
theorem v1_3_7_1 : Floor4 α 1 3 7 1 38 :=
  floor4_step 1 3 7 1 38 0 20 21 36 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_7_1) (fun _ => v1_3_6_1) (fun _ => v1_3_7_0) (fun _ => v0_4_7_1) (by decide)
theorem v1_3_8_0 : Floor4 α 1 3 8 0 61 :=
  floor4_step 1 3 8 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_3_8_0) (fun _ => v1_2_8_0) (fun _ => v1_3_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_4_0_7 : Floor4 α 1 4 0 7 61 :=
  floor4_step 1 4 0 7 61 26 36 0 36 0 (by decide)
    (fun _ => v0_4_0_7) (fun _ => v1_3_0_7) (fun _ => floor_zero _) (fun _ => v1_4_0_6) (fun _ => floor_zero _) (by decide)
theorem v1_4_1_6 : Floor4 α 1 4 1 6 42 :=
  floor4_step 1 4 1 6 42 0 21 36 25 31 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_6) (fun _ => v1_4_0_6) (fun _ => v1_4_1_5) (fun _ => v0_5_1_6) (by decide)
theorem v1_4_2_5 : Floor4 α 1 4 2 5 40 :=
  floor4_step 1 4 2 5 40 0 19 25 26 29 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_5) (fun _ => v1_4_1_5) (fun _ => v1_4_2_4) (fun _ => v0_5_2_5) (by decide)
theorem v1_4_3_4 : Floor4 α 1 4 3 4 41 :=
  floor4_step 1 4 3 4 41 0 19 26 28 30 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_4) (fun _ => v1_4_2_4) (fun _ => v1_4_3_3) (fun _ => v0_5_3_4) (by decide)
theorem v1_4_4_3 : Floor4 α 1 4 4 3 41 :=
  floor4_step 1 4 4 3 41 0 19 28 26 30 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_3) (fun _ => v1_4_3_3) (fun _ => v1_4_4_2) (fun _ => v0_5_4_3) (by decide)
theorem v1_4_5_2 : Floor4 α 1 4 5 2 40 :=
  floor4_step 1 4 5 2 40 0 19 26 25 29 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_2) (fun _ => v1_4_4_2) (fun _ => v1_4_5_1) (fun _ => v0_5_5_2) (by decide)
theorem v1_4_6_1 : Floor4 α 1 4 6 1 42 :=
  floor4_step 1 4 6 1 42 0 21 25 36 31 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_6_1) (fun _ => v1_4_5_1) (fun _ => v1_4_6_0) (fun _ => v0_5_6_1) (by decide)
theorem v1_4_7_0 : Floor4 α 1 4 7 0 61 :=
  floor4_step 1 4 7 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_4_7_0) (fun _ => v1_3_7_0) (fun _ => v1_4_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_6 : Floor4 α 1 5 0 6 61 :=
  floor4_step 1 5 0 6 61 26 36 0 36 0 (by decide)
    (fun _ => v0_5_0_6) (fun _ => v1_4_0_6) (fun _ => floor_zero _) (fun _ => v1_5_0_5) (fun _ => floor_zero _) (by decide)
theorem v1_5_1_5 : Floor4 α 1 5 1 5 48 :=
  floor4_step 1 5 1 5 48 19 25 36 30 0 (by decide)
    (fun _ => v0_5_1_5) (fun _ => v1_4_1_5) (fun _ => v1_5_0_5) (fun _ => v1_5_1_4) (fun _ => floor_zero _) (by decide)
theorem v1_5_2_4 : Floor4 α 1 5 2 4 50 :=
  floor4_step 1 5 2 4 50 0 26 30 33 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_4) (fun _ => v1_5_1_4) (fun _ => v1_5_2_3) (fun _ => v0_6_2_4) (by decide)
theorem v1_5_3_3 : Floor4 α 1 5 3 3 52 :=
  floor4_step 1 5 3 3 52 20 28 33 33 0 (by decide)
    (fun _ => v0_5_3_3) (fun _ => v1_4_3_3) (fun _ => v1_5_2_3) (fun _ => v1_5_3_2) (fun _ => floor_zero _) (by decide)
theorem v1_5_4_2 : Floor4 α 1 5 4 2 50 :=
  floor4_step 1 5 4 2 50 0 26 33 30 37 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_2) (fun _ => v1_5_3_2) (fun _ => v1_5_4_1) (fun _ => v0_6_4_2) (by decide)
theorem v1_5_5_1 : Floor4 α 1 5 5 1 48 :=
  floor4_step 1 5 5 1 48 19 25 30 36 0 (by decide)
    (fun _ => v0_5_5_1) (fun _ => v1_4_5_1) (fun _ => v1_5_4_1) (fun _ => v1_5_5_0) (fun _ => floor_zero _) (by decide)
theorem v1_5_6_0 : Floor4 α 1 5 6 0 61 :=
  floor4_step 1 5 6 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_5_6_0) (fun _ => v1_4_6_0) (fun _ => v1_5_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_6_0_5 : Floor4 α 1 6 0 5 61 :=
  floor4_step 1 6 0 5 61 26 36 0 36 0 (by decide)
    (fun _ => v0_6_0_5) (fun _ => v1_5_0_5) (fun _ => floor_zero _) (fun _ => v1_6_0_4) (fun _ => floor_zero _) (by decide)
theorem v1_6_1_4 : Floor4 α 1 6 1 4 54 :=
  floor4_step 1 6 1 4 54 22 30 36 34 0 (by decide)
    (fun _ => v0_6_1_4) (fun _ => v1_5_1_4) (fun _ => v1_6_0_4) (fun _ => v1_6_1_3) (fun _ => floor_zero _) (by decide)
theorem v1_6_2_3 : Floor4 α 1 6 2 3 58 :=
  floor4_step 1 6 2 3 58 0 33 34 36 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_3) (fun _ => v1_6_1_3) (fun _ => v1_6_2_2) (fun _ => v0_7_2_3) (by decide)
theorem v1_6_3_2 : Floor4 α 1 6 3 2 58 :=
  floor4_step 1 6 3 2 58 0 33 36 34 43 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_3_2) (fun _ => v1_6_2_2) (fun _ => v1_6_3_1) (fun _ => v0_7_3_2) (by decide)
theorem v1_6_4_1 : Floor4 α 1 6 4 1 54 :=
  floor4_step 1 6 4 1 54 22 30 34 36 0 (by decide)
    (fun _ => v0_6_4_1) (fun _ => v1_5_4_1) (fun _ => v1_6_3_1) (fun _ => v1_6_4_0) (fun _ => floor_zero _) (by decide)
theorem v1_6_5_0 : Floor4 α 1 6 5 0 61 :=
  floor4_step 1 6 5 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_6_5_0) (fun _ => v1_5_5_0) (fun _ => v1_6_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_7_0_4 : Floor4 α 1 7 0 4 61 :=
  floor4_step 1 7 0 4 61 26 36 0 36 0 (by decide)
    (fun _ => v0_7_0_4) (fun _ => v1_6_0_4) (fun _ => floor_zero _) (fun _ => v1_7_0_3) (fun _ => floor_zero _) (by decide)
theorem v1_7_1_3 : Floor4 α 1 7 1 3 59 :=
  floor4_step 1 7 1 3 59 25 34 36 36 0 (by decide)
    (fun _ => v0_7_1_3) (fun _ => v1_6_1_3) (fun _ => v1_7_0_3) (fun _ => v1_7_1_2) (fun _ => floor_zero _) (by decide)
theorem v1_7_2_2 : Floor4 α 1 7 2 2 61 :=
  floor4_step 1 7 2 2 61 26 36 36 36 0 (by decide)
    (fun _ => v0_7_2_2) (fun _ => v1_6_2_2) (fun _ => v1_7_1_2) (fun _ => v1_7_2_1) (fun _ => floor_zero _) (by decide)
theorem v1_7_3_1 : Floor4 α 1 7 3 1 59 :=
  floor4_step 1 7 3 1 59 25 34 36 36 0 (by decide)
    (fun _ => v0_7_3_1) (fun _ => v1_6_3_1) (fun _ => v1_7_2_1) (fun _ => v1_7_3_0) (fun _ => floor_zero _) (by decide)
theorem v1_7_4_0 : Floor4 α 1 7 4 0 61 :=
  floor4_step 1 7 4 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_7_4_0) (fun _ => v1_6_4_0) (fun _ => v1_7_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_8_0_3 : Floor4 α 1 8 0 3 61 :=
  floor4_step 1 8 0 3 61 26 36 0 36 0 (by decide)
    (fun _ => v0_8_0_3) (fun _ => v1_7_0_3) (fun _ => floor_zero _) (fun _ => v1_8_0_2) (fun _ => floor_zero _) (by decide)
theorem v1_8_1_2 : Floor4 α 1 8 1 2 61 :=
  floor4_step 1 8 1 2 61 26 36 36 36 0 (by decide)
    (fun _ => v0_8_1_2) (fun _ => v1_7_1_2) (fun _ => v1_8_0_2) (fun _ => v1_8_1_1) (fun _ => floor_zero _) (by decide)
theorem v1_8_2_1 : Floor4 α 1 8 2 1 61 :=
  floor4_step 1 8 2 1 61 26 36 36 36 0 (by decide)
    (fun _ => v0_8_2_1) (fun _ => v1_7_2_1) (fun _ => v1_8_1_1) (fun _ => v1_8_2_0) (fun _ => floor_zero _) (by decide)
theorem v1_8_3_0 : Floor4 α 1 8 3 0 61 :=
  floor4_step 1 8 3 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_8_3_0) (fun _ => v1_7_3_0) (fun _ => v1_8_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_9_0_2 : Floor4 α 1 9 0 2 61 :=
  floor4_step 1 9 0 2 61 26 36 0 36 0 (by decide)
    (fun _ => v0_9_0_2) (fun _ => v1_8_0_2) (fun _ => floor_zero _) (fun _ => v1_9_0_1) (fun _ => floor_zero _) (by decide)
theorem v1_9_1_1 : Floor4 α 1 9 1 1 61 :=
  floor4_step 1 9 1 1 61 26 36 36 36 0 (by decide)
    (fun _ => v0_9_1_1) (fun _ => v1_8_1_1) (fun _ => v1_9_0_1) (fun _ => v1_9_1_0) (fun _ => floor_zero _) (by decide)
theorem v1_9_2_0 : Floor4 α 1 9 2 0 61 :=
  floor4_step 1 9 2 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_9_2_0) (fun _ => v1_8_2_0) (fun _ => v1_9_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_10_0_1 : Floor4 α 1 10 0 1 61 :=
  floor4_step 1 10 0 1 61 26 36 0 36 0 (by decide)
    (fun _ => v0_10_0_1) (fun _ => v1_9_0_1) (fun _ => floor_zero _) (fun _ => v1_10_0_0) (fun _ => floor_zero _) (by decide)
theorem v1_10_1_0 : Floor4 α 1 10 1 0 61 :=
  floor4_step 1 10 1 0 61 26 36 36 0 0 (by decide)
    (fun _ => v0_10_1_0) (fun _ => v1_9_1_0) (fun _ => v1_10_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_11_0_0 : Floor4 α 1 11 0 0 61 :=
  floor4_step 1 11 0 0 61 26 36 0 0 0 (by decide)
    (fun _ => v0_11_0_0) (fun _ => v1_10_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_1_0_8 : Floor4 α 2 1 0 8 49 :=
  floor4_step 2 1 0 8 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_8) (fun _ => floor_zero _) (fun _ => v2_1_0_7) (fun _ => v1_2_0_8) (by decide)
theorem v2_1_1_7 : Floor4 α 2 1 1 7 27 :=
  floor4_step 2 1 1 7 27 0 13 27 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_7) (fun _ => v2_1_0_7) (fun _ => v2_1_1_6) (fun _ => v1_2_1_7) (by decide)
theorem v2_1_2_6 : Floor4 α 2 1 2 6 21 :=
  floor4_step 2 1 2 6 21 0 9 13 11 16 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_6) (fun _ => v2_1_1_6) (fun _ => v2_1_2_5) (fun _ => v1_2_2_6) (by decide)
theorem v2_1_3_5 : Floor4 α 2 1 3 5 21 :=
  floor4_step 2 1 3 5 21 0 9 11 12 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_5) (fun _ => v2_1_2_5) (fun _ => v2_1_3_4) (fun _ => v1_2_3_5) (by decide)
theorem v2_1_4_4 : Floor4 α 2 1 4 4 21 :=
  floor4_step 2 1 4 4 21 0 9 12 12 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_4) (fun _ => v2_1_3_4) (fun _ => v2_1_4_3) (fun _ => v1_2_4_4) (by decide)
theorem v2_1_5_3 : Floor4 α 2 1 5 3 21 :=
  floor4_step 2 1 5 3 21 0 9 12 11 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_3) (fun _ => v2_1_4_3) (fun _ => v2_1_5_2) (fun _ => v1_2_5_3) (by decide)
theorem v2_1_6_2 : Floor4 α 2 1 6 2 21 :=
  floor4_step 2 1 6 2 21 0 9 11 13 16 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_2) (fun _ => v2_1_5_2) (fun _ => v2_1_6_1) (fun _ => v1_2_6_2) (by decide)
theorem v2_1_7_1 : Floor4 α 2 1 7 1 27 :=
  floor4_step 2 1 7 1 27 0 13 13 27 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_1) (fun _ => v2_1_6_1) (fun _ => v2_1_7_0) (fun _ => v1_2_7_1) (by decide)
theorem v2_1_8_0 : Floor4 α 2 1 8 0 49 :=
  floor4_step 2 1 8 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_0) (fun _ => v2_1_7_0) (fun _ => floor_zero _) (fun _ => v1_2_8_0) (by decide)
theorem v2_2_0_7 : Floor4 α 2 2 0 7 49 :=
  floor4_step 2 2 0 7 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_7) (fun _ => floor_zero _) (fun _ => v2_2_0_6) (fun _ => v1_3_0_7) (by decide)
theorem v2_2_1_6 : Floor4 α 2 2 1 6 29 :=
  floor4_step 2 2 1 6 29 0 13 27 15 21 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_6) (fun _ => v2_2_0_6) (fun _ => v2_2_1_5) (fun _ => v1_3_1_6) (by decide)
theorem v2_2_2_5 : Floor4 α 2 2 2 5 26 :=
  floor4_step 2 2 2 5 26 0 11 15 16 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_5) (fun _ => v2_2_1_5) (fun _ => v2_2_2_4) (fun _ => v1_3_2_5) (by decide)
theorem v2_2_3_4 : Floor4 α 2 2 3 4 28 :=
  floor4_step 2 2 3 4 28 0 12 16 18 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_4) (fun _ => v2_2_2_4) (fun _ => v2_2_3_3) (fun _ => v1_3_3_4) (by decide)
theorem v2_2_4_3 : Floor4 α 2 2 4 3 28 :=
  floor4_step 2 2 4 3 28 0 12 18 16 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_3) (fun _ => v2_2_3_3) (fun _ => v2_2_4_2) (fun _ => v1_3_4_3) (by decide)
theorem v2_2_5_2 : Floor4 α 2 2 5 2 26 :=
  floor4_step 2 2 5 2 26 0 11 16 15 19 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_2) (fun _ => v2_2_4_2) (fun _ => v2_2_5_1) (fun _ => v1_3_5_2) (by decide)
theorem v2_2_6_1 : Floor4 α 2 2 6 1 29 :=
  floor4_step 2 2 6 1 29 0 13 15 27 21 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_1) (fun _ => v2_2_5_1) (fun _ => v2_2_6_0) (fun _ => v1_3_6_1) (by decide)
theorem v2_2_7_0 : Floor4 α 2 2 7 0 49 :=
  floor4_step 2 2 7 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_0) (fun _ => v2_2_6_0) (fun _ => floor_zero _) (fun _ => v1_3_7_0) (by decide)
theorem v2_3_0_6 : Floor4 α 2 3 0 6 49 :=
  floor4_step 2 3 0 6 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_6) (fun _ => floor_zero _) (fun _ => v2_3_0_5) (fun _ => v1_4_0_6) (by decide)
theorem v2_3_1_5 : Floor4 α 2 3 1 5 34 :=
  floor4_step 2 3 1 5 34 0 15 27 20 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_5) (fun _ => v2_3_0_5) (fun _ => v2_3_1_4) (fun _ => v1_4_1_5) (by decide)
theorem v2_3_2_4 : Floor4 α 2 3 2 4 36 :=
  floor4_step 2 3 2 4 36 0 16 20 23 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_4) (fun _ => v2_3_1_4) (fun _ => v2_3_2_3) (fun _ => v1_4_2_4) (by decide)
theorem v2_3_3_3 : Floor4 α 2 3 3 3 38 :=
  floor4_step 2 3 3 3 38 0 18 23 23 28 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_3) (fun _ => v2_3_2_3) (fun _ => v2_3_3_2) (fun _ => v1_4_3_3) (by decide)
theorem v2_3_4_2 : Floor4 α 2 3 4 2 36 :=
  floor4_step 2 3 4 2 36 0 16 23 20 26 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_2) (fun _ => v2_3_3_2) (fun _ => v2_3_4_1) (fun _ => v1_4_4_2) (by decide)
theorem v2_3_5_1 : Floor4 α 2 3 5 1 34 :=
  floor4_step 2 3 5 1 34 0 15 20 27 25 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_1) (fun _ => v2_3_4_1) (fun _ => v2_3_5_0) (fun _ => v1_4_5_1) (by decide)
theorem v2_3_6_0 : Floor4 α 2 3 6 0 49 :=
  floor4_step 2 3 6 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_0) (fun _ => v2_3_5_0) (fun _ => floor_zero _) (fun _ => v1_4_6_0) (by decide)
theorem v2_4_0_5 : Floor4 α 2 4 0 5 49 :=
  floor4_step 2 4 0 5 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_5) (fun _ => floor_zero _) (fun _ => v2_4_0_4) (fun _ => v1_5_0_5) (by decide)
theorem v2_4_1_4 : Floor4 α 2 4 1 4 41 :=
  floor4_step 2 4 1 4 41 0 20 27 24 30 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_4) (fun _ => v2_4_0_4) (fun _ => v2_4_1_3) (fun _ => v1_5_1_4) (by decide)
theorem v2_4_2_3 : Floor4 α 2 4 2 3 45 :=
  floor4_step 2 4 2 3 45 0 23 24 27 33 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_3) (fun _ => v2_4_1_3) (fun _ => v2_4_2_2) (fun _ => v1_5_2_3) (by decide)
theorem v2_4_3_2 : Floor4 α 2 4 3 2 45 :=
  floor4_step 2 4 3 2 45 0 23 27 24 33 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_2) (fun _ => v2_4_2_2) (fun _ => v2_4_3_1) (fun _ => v1_5_3_2) (by decide)
theorem v2_4_4_1 : Floor4 α 2 4 4 1 41 :=
  floor4_step 2 4 4 1 41 0 20 24 27 30 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_1) (fun _ => v2_4_3_1) (fun _ => v2_4_4_0) (fun _ => v1_5_4_1) (by decide)
theorem v2_4_5_0 : Floor4 α 2 4 5 0 49 :=
  floor4_step 2 4 5 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_0) (fun _ => v2_4_4_0) (fun _ => floor_zero _) (fun _ => v1_5_5_0) (by decide)
theorem v2_5_0_4 : Floor4 α 2 5 0 4 49 :=
  floor4_step 2 5 0 4 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_4) (fun _ => floor_zero _) (fun _ => v2_5_0_3) (fun _ => v1_6_0_4) (by decide)
theorem v2_5_1_3 : Floor4 α 2 5 1 3 46 :=
  floor4_step 2 5 1 3 46 0 24 27 27 34 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_3) (fun _ => v2_5_0_3) (fun _ => v2_5_1_2) (fun _ => v1_6_1_3) (by decide)
theorem v2_5_2_2 : Floor4 α 2 5 2 2 49 :=
  floor4_step 2 5 2 2 49 0 27 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_2) (fun _ => v2_5_1_2) (fun _ => v2_5_2_1) (fun _ => v1_6_2_2) (by decide)
theorem v2_5_3_1 : Floor4 α 2 5 3 1 46 :=
  floor4_step 2 5 3 1 46 0 24 27 27 34 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_1) (fun _ => v2_5_2_1) (fun _ => v2_5_3_0) (fun _ => v1_6_3_1) (by decide)
theorem v2_5_4_0 : Floor4 α 2 5 4 0 49 :=
  floor4_step 2 5 4 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_0) (fun _ => v2_5_3_0) (fun _ => floor_zero _) (fun _ => v1_6_4_0) (by decide)
theorem v2_6_0_3 : Floor4 α 2 6 0 3 49 :=
  floor4_step 2 6 0 3 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_3) (fun _ => floor_zero _) (fun _ => v2_6_0_2) (fun _ => v1_7_0_3) (by decide)
theorem v2_6_1_2 : Floor4 α 2 6 1 2 49 :=
  floor4_step 2 6 1 2 49 0 27 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_2) (fun _ => v2_6_0_2) (fun _ => v2_6_1_1) (fun _ => v1_7_1_2) (by decide)
theorem v2_6_2_1 : Floor4 α 2 6 2 1 49 :=
  floor4_step 2 6 2 1 49 0 27 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_1) (fun _ => v2_6_1_1) (fun _ => v2_6_2_0) (fun _ => v1_7_2_1) (by decide)
theorem v2_6_3_0 : Floor4 α 2 6 3 0 49 :=
  floor4_step 2 6 3 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_0) (fun _ => v2_6_2_0) (fun _ => floor_zero _) (fun _ => v1_7_3_0) (by decide)
theorem v2_7_0_2 : Floor4 α 2 7 0 2 49 :=
  floor4_step 2 7 0 2 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_0_2) (fun _ => floor_zero _) (fun _ => v2_7_0_1) (fun _ => v1_8_0_2) (by decide)
theorem v2_7_1_1 : Floor4 α 2 7 1 1 49 :=
  floor4_step 2 7 1 1 49 0 27 27 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_1_1) (fun _ => v2_7_0_1) (fun _ => v2_7_1_0) (fun _ => v1_8_1_1) (by decide)
theorem v2_7_2_0 : Floor4 α 2 7 2 0 49 :=
  floor4_step 2 7 2 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_6_2_0) (fun _ => v2_7_1_0) (fun _ => floor_zero _) (fun _ => v1_8_2_0) (by decide)
theorem v2_8_0_1 : Floor4 α 2 8 0 1 49 :=
  floor4_step 2 8 0 1 49 0 27 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_0_1) (fun _ => floor_zero _) (fun _ => v2_8_0_0) (fun _ => v1_9_0_1) (by decide)
theorem v2_8_1_0 : Floor4 α 2 8 1 0 49 :=
  floor4_step 2 8 1 0 49 0 27 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_7_1_0) (fun _ => v2_8_0_0) (fun _ => floor_zero _) (fun _ => v1_9_1_0) (by decide)
theorem v2_9_0_0 : Floor4 α 2 9 0 0 49 :=
  floor4_step 2 9 0 0 49 0 27 0 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_8_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_10_0_0) (by decide)
theorem v3_1_0_6 : Floor4 α 3 1 0 6 36 :=
  floor4_step 3 1 0 6 36 0 18 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_6) (fun _ => floor_zero _) (fun _ => v3_1_0_5) (fun _ => v2_2_0_6) (by decide)
theorem v3_1_1_5 : Floor4 α 3 1 1 5 22 :=
  floor4_step 3 1 1 5 22 0 7 18 11 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_5) (fun _ => v3_1_0_5) (fun _ => v3_1_1_4) (fun _ => v2_2_1_5) (by decide)
theorem v3_1_2_4 : Floor4 α 3 1 2 4 23 :=
  floor4_step 3 1 2 4 23 0 10 11 14 16 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_4) (fun _ => v3_1_1_4) (fun _ => v3_1_2_3) (fun _ => v2_2_2_4) (by decide)
theorem v3_1_3_3 : Floor4 α 3 1 3 3 26 :=
  floor4_step 3 1 3 3 26 0 11 14 14 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_3) (fun _ => v3_1_2_3) (fun _ => v3_1_3_2) (fun _ => v2_2_3_3) (by decide)
theorem v3_1_4_2 : Floor4 α 3 1 4 2 23 :=
  floor4_step 3 1 4 2 23 0 10 14 11 16 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_2) (fun _ => v3_1_3_2) (fun _ => v3_1_4_1) (fun _ => v2_2_4_2) (by decide)
theorem v3_1_5_1 : Floor4 α 3 1 5 1 22 :=
  floor4_step 3 1 5 1 22 0 7 11 18 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_1) (fun _ => v3_1_4_1) (fun _ => v3_1_5_0) (fun _ => v2_2_5_1) (by decide)
theorem v3_1_6_0 : Floor4 α 3 1 6 0 36 :=
  floor4_step 3 1 6 0 36 0 18 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_0) (fun _ => v3_1_5_0) (fun _ => floor_zero _) (fun _ => v2_2_6_0) (by decide)
theorem v3_2_0_5 : Floor4 α 3 2 0 5 36 :=
  floor4_step 3 2 0 5 36 0 18 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_5) (fun _ => floor_zero _) (fun _ => v3_2_0_4) (fun _ => v2_3_0_5) (by decide)
theorem v3_2_1_4 : Floor4 α 3 2 1 4 28 :=
  floor4_step 3 2 1 4 28 0 11 18 15 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_4) (fun _ => v3_2_0_4) (fun _ => v3_2_1_3) (fun _ => v2_3_1_4) (by decide)
theorem v3_2_2_3 : Floor4 α 3 2 2 3 32 :=
  floor4_step 3 2 2 3 32 0 14 15 18 23 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_3) (fun _ => v3_2_1_3) (fun _ => v3_2_2_2) (fun _ => v2_3_2_3) (by decide)
theorem v3_2_3_2 : Floor4 α 3 2 3 2 32 :=
  floor4_step 3 2 3 2 32 0 14 18 15 23 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_2) (fun _ => v3_2_2_2) (fun _ => v3_2_3_1) (fun _ => v2_3_3_2) (by decide)
theorem v3_2_4_1 : Floor4 α 3 2 4 1 28 :=
  floor4_step 3 2 4 1 28 0 11 15 18 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_1) (fun _ => v3_2_3_1) (fun _ => v3_2_4_0) (fun _ => v2_3_4_1) (by decide)
theorem v3_2_5_0 : Floor4 α 3 2 5 0 36 :=
  floor4_step 3 2 5 0 36 0 18 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_0) (fun _ => v3_2_4_0) (fun _ => floor_zero _) (fun _ => v2_3_5_0) (by decide)
theorem v3_3_0_4 : Floor4 α 3 3 0 4 36 :=
  floor4_step 3 3 0 4 36 0 18 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_4) (fun _ => floor_zero _) (fun _ => v3_3_0_3) (fun _ => v2_4_0_4) (by decide)
theorem v3_3_1_3 : Floor4 α 3 3 1 3 33 :=
  floor4_step 3 3 1 3 33 0 15 18 18 24 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_3) (fun _ => v3_3_0_3) (fun _ => v3_3_1_2) (fun _ => v2_4_1_3) (by decide)
theorem v3_3_2_2 : Floor4 α 3 3 2 2 36 :=
  floor4_step 3 3 2 2 36 0 18 18 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_2) (fun _ => v3_3_1_2) (fun _ => v3_3_2_1) (fun _ => v2_4_2_2) (by decide)
theorem v3_3_3_1 : Floor4 α 3 3 3 1 33 :=
  floor4_step 3 3 3 1 33 0 15 18 18 24 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_1) (fun _ => v3_3_2_1) (fun _ => v3_3_3_0) (fun _ => v2_4_3_1) (by decide)
theorem v3_3_4_0 : Floor4 α 3 3 4 0 36 :=
  floor4_step 3 3 4 0 36 0 18 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_0) (fun _ => v3_3_3_0) (fun _ => floor_zero _) (fun _ => v2_4_4_0) (by decide)
theorem v3_4_0_3 : Floor4 α 3 4 0 3 36 :=
  floor4_step 3 4 0 3 36 0 18 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_3) (fun _ => floor_zero _) (fun _ => v3_4_0_2) (fun _ => v2_5_0_3) (by decide)
theorem v3_4_1_2 : Floor4 α 3 4 1 2 36 :=
  floor4_step 3 4 1 2 36 0 18 18 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_2) (fun _ => v3_4_0_2) (fun _ => v3_4_1_1) (fun _ => v2_5_1_2) (by decide)
theorem v3_4_2_1 : Floor4 α 3 4 2 1 36 :=
  floor4_step 3 4 2 1 36 0 18 18 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_1) (fun _ => v3_4_1_1) (fun _ => v3_4_2_0) (fun _ => v2_5_2_1) (by decide)
theorem v3_4_3_0 : Floor4 α 3 4 3 0 36 :=
  floor4_step 3 4 3 0 36 0 18 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_0) (fun _ => v3_4_2_0) (fun _ => floor_zero _) (fun _ => v2_5_3_0) (by decide)
theorem v3_5_0_2 : Floor4 α 3 5 0 2 36 :=
  floor4_step 3 5 0 2 36 0 18 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_2) (fun _ => floor_zero _) (fun _ => v3_5_0_1) (fun _ => v2_6_0_2) (by decide)
theorem v3_5_1_1 : Floor4 α 3 5 1 1 36 :=
  floor4_step 3 5 1 1 36 0 18 18 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_1) (fun _ => v3_5_0_1) (fun _ => v3_5_1_0) (fun _ => v2_6_1_1) (by decide)
theorem v3_5_2_0 : Floor4 α 3 5 2 0 36 :=
  floor4_step 3 5 2 0 36 0 18 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_0) (fun _ => v3_5_1_0) (fun _ => floor_zero _) (fun _ => v2_6_2_0) (by decide)
theorem v3_6_0_1 : Floor4 α 3 6 0 1 36 :=
  floor4_step 3 6 0 1 36 0 18 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_1) (fun _ => floor_zero _) (fun _ => v3_6_0_0) (fun _ => v2_7_0_1) (by decide)
theorem v3_6_1_0 : Floor4 α 3 6 1 0 36 :=
  floor4_step 3 6 1 0 36 0 18 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_0) (fun _ => v3_6_0_0) (fun _ => floor_zero _) (fun _ => v2_7_1_0) (by decide)
theorem v3_7_0_0 : Floor4 α 3 7 0 0 36 :=
  floor4_step 3 7 0 0 36 0 18 0 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_6_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_8_0_0) (by decide)
theorem v4_1_0_4 : Floor4 α 4 1 0 4 25 :=
  floor4_step 4 1 0 4 25 0 11 0 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_4) (fun _ => floor_zero _) (fun _ => v4_1_0_3) (fun _ => v3_2_0_4) (by decide)
theorem v4_1_1_3 : Floor4 α 4 1 1 3 22 :=
  floor4_step 4 1 1 3 22 0 8 11 11 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_3) (fun _ => v4_1_0_3) (fun _ => v4_1_1_2) (fun _ => v3_2_1_3) (by decide)
theorem v4_1_2_2 : Floor4 α 4 1 2 2 25 :=
  floor4_step 4 1 2 2 25 0 11 11 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_2) (fun _ => v4_1_1_2) (fun _ => v4_1_2_1) (fun _ => v3_2_2_2) (by decide)
theorem v4_1_3_1 : Floor4 α 4 1 3 1 22 :=
  floor4_step 4 1 3 1 22 0 8 11 11 15 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_1) (fun _ => v4_1_2_1) (fun _ => v4_1_3_0) (fun _ => v3_2_3_1) (by decide)
theorem v4_1_4_0 : Floor4 α 4 1 4 0 25 :=
  floor4_step 4 1 4 0 25 0 11 11 0 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_0) (fun _ => v4_1_3_0) (fun _ => floor_zero _) (fun _ => v3_2_4_0) (by decide)
theorem v4_2_0_3 : Floor4 α 4 2 0 3 25 :=
  floor4_step 4 2 0 3 25 0 11 0 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_3) (fun _ => floor_zero _) (fun _ => v4_2_0_2) (fun _ => v3_3_0_3) (by decide)
theorem v4_2_1_2 : Floor4 α 4 2 1 2 25 :=
  floor4_step 4 2 1 2 25 0 11 11 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_2) (fun _ => v4_2_0_2) (fun _ => v4_2_1_1) (fun _ => v3_3_1_2) (by decide)
theorem v4_2_2_1 : Floor4 α 4 2 2 1 25 :=
  floor4_step 4 2 2 1 25 0 11 11 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_1) (fun _ => v4_2_1_1) (fun _ => v4_2_2_0) (fun _ => v3_3_2_1) (by decide)
theorem v4_2_3_0 : Floor4 α 4 2 3 0 25 :=
  floor4_step 4 2 3 0 25 0 11 11 0 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_0) (fun _ => v4_2_2_0) (fun _ => floor_zero _) (fun _ => v3_3_3_0) (by decide)
theorem v4_3_0_2 : Floor4 α 4 3 0 2 25 :=
  floor4_step 4 3 0 2 25 0 11 0 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_2) (fun _ => floor_zero _) (fun _ => v4_3_0_1) (fun _ => v3_4_0_2) (by decide)
theorem v4_3_1_1 : Floor4 α 4 3 1 1 25 :=
  floor4_step 4 3 1 1 25 0 11 11 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_1) (fun _ => v4_3_0_1) (fun _ => v4_3_1_0) (fun _ => v3_4_1_1) (by decide)
theorem v4_3_2_0 : Floor4 α 4 3 2 0 25 :=
  floor4_step 4 3 2 0 25 0 11 11 0 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_0) (fun _ => v4_3_1_0) (fun _ => floor_zero _) (fun _ => v3_4_2_0) (by decide)
theorem v4_4_0_1 : Floor4 α 4 4 0 1 25 :=
  floor4_step 4 4 0 1 25 0 11 0 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_1) (fun _ => floor_zero _) (fun _ => v4_4_0_0) (fun _ => v3_5_0_1) (by decide)
theorem v4_4_1_0 : Floor4 α 4 4 1 0 25 :=
  floor4_step 4 4 1 0 25 0 11 11 0 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_0) (fun _ => v4_4_0_0) (fun _ => floor_zero _) (fun _ => v3_5_1_0) (by decide)
theorem v4_5_0_0 : Floor4 α 4 5 0 0 25 :=
  floor4_step 4 5 0 0 25 0 11 0 0 18 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_6_0_0) (by decide)
theorem v5_1_0_2 : Floor4 α 5 1 0 2 17 :=
  floor4_step 5 1 0 2 17 0 8 0 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_2) (fun _ => floor_zero _) (fun _ => v5_1_0_1) (fun _ => v4_2_0_2) (by decide)
theorem v5_1_1_1 : Floor4 α 5 1 1 1 17 :=
  floor4_step 5 1 1 1 17 0 8 8 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_1) (fun _ => v5_1_0_1) (fun _ => v5_1_1_0) (fun _ => v4_2_1_1) (by decide)
theorem v5_1_2_0 : Floor4 α 5 1 2 0 17 :=
  floor4_step 5 1 2 0 17 0 8 8 0 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_0) (fun _ => v5_1_1_0) (fun _ => floor_zero _) (fun _ => v4_2_2_0) (by decide)
theorem v5_2_0_1 : Floor4 α 5 2 0 1 17 :=
  floor4_step 5 2 0 1 17 0 8 0 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_1) (fun _ => floor_zero _) (fun _ => v5_2_0_0) (fun _ => v4_3_0_1) (by decide)
theorem v5_2_1_0 : Floor4 α 5 2 1 0 17 :=
  floor4_step 5 2 1 0 17 0 8 8 0 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_0) (fun _ => v5_2_0_0) (fun _ => floor_zero _) (fun _ => v4_3_1_0) (by decide)
theorem v5_3_0_0 : Floor4 α 5 3 0 0 17 :=
  floor4_step 5 3 0 0 17 0 8 0 0 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_4_0_0) (by decide)
theorem v6_1_0_0 : Floor4 α 6 1 0 0 16 :=
  floor4_base 6 1 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
