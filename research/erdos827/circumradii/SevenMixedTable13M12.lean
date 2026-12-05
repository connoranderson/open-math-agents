import SevenMixedTable13M11
/-! Definitions for the seven-parameter comparison. -/

namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_12 : Floor4 α 0 0 0 12 45 :=
  floor4_step 0 0 0 12 45 0 0 0 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_11 : Floor4 α 0 0 1 11 26 :=
  floor4_step 0 0 1 11 26 0 0 26 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_11) (fun _ => v0_0_1_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_10 : Floor4 α 0 0 2 10 22 :=
  floor4_step 0 0 2 10 22 0 0 14 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_10) (fun _ => v0_0_2_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_9 : Floor4 α 0 0 3 9 20 :=
  floor4_step 0 0 3 9 20 0 0 12 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_9) (fun _ => v0_0_3_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_8 : Floor4 α 0 0 4 8 19 :=
  floor4_step 0 0 4 8 19 0 0 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_8) (fun _ => v0_0_4_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_7 : Floor4 α 0 0 5 7 19 :=
  floor4_step 0 0 5 7 19 0 0 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_7) (fun _ => v0_0_5_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_6 : Floor4 α 0 0 6 6 19 :=
  floor4_step 0 0 6 6 19 0 0 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_6) (fun _ => v0_0_6_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_5 : Floor4 α 0 0 7 5 19 :=
  floor4_step 0 0 7 5 19 0 0 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_5) (fun _ => v0_0_7_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_4 : Floor4 α 0 0 8 4 19 :=
  floor4_step 0 0 8 4 19 0 0 11 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_4) (fun _ => v0_0_8_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_3 : Floor4 α 0 0 9 3 20 :=
  floor4_step 0 0 9 3 20 0 0 11 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_3) (fun _ => v0_0_9_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_2 : Floor4 α 0 0 10 2 22 :=
  floor4_step 0 0 10 2 22 0 0 12 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_2) (fun _ => v0_0_10_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_1 : Floor4 α 0 0 11 1 26 :=
  floor4_step 0 0 11 1 26 0 0 14 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_1) (fun _ => v0_0_11_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_0 : Floor4 α 0 0 12 0 45 :=
  floor4_step 0 0 12 0 45 0 0 26 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_9 : Floor4 α 0 1 2 9 22 :=
  floor4_step 0 1 2 9 22 0 12 14 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_9) (fun _ => v0_1_1_9) (fun _ => v0_1_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_8 : Floor4 α 0 1 3 8 20 :=
  floor4_step 0 1 3 8 20 0 11 12 11 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_8) (fun _ => v0_1_2_8) (fun _ => v0_1_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_3 : Floor4 α 0 1 8 3 20 :=
  floor4_step 0 1 8 3 20 0 11 11 12 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_3) (fun _ => v0_1_7_3) (fun _ => v0_1_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_2 : Floor4 α 0 1 9 2 22 :=
  floor4_step 0 1 9 2 22 0 12 12 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_2) (fun _ => v0_1_8_2) (fun _ => v0_1_9_1) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_10 : Floor4 α 1 0 0 10 36 :=
  floor4_step 1 0 0 10 36 14 0 0 20 0 (by decide)
    (fun _ => v0_0_0_10) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_9) (fun _ => floor_zero _) (by decide)
theorem v1_0_1_9 : Floor4 α 1 0 1 9 20 :=
  floor4_step 1 0 1 9 20 7 0 20 10 0 (by decide)
    (fun _ => v0_0_1_9) (fun _ => floor_zero _) (fun _ => v1_0_0_9) (fun _ => v1_0_1_8) (fun _ => floor_zero _) (by decide)
theorem v1_0_2_8 : Floor4 α 1 0 2 8 15 :=
  floor4_step 1 0 2 8 15 0 0 10 7 12 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_8) (fun _ => v1_0_2_7) (fun _ => v0_1_2_8) (by decide)
theorem v1_0_3_7 : Floor4 α 1 0 3 7 14 :=
  floor4_step 1 0 3 7 14 0 0 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_7) (fun _ => v1_0_3_6) (fun _ => v0_1_3_7) (by decide)
theorem v1_0_4_6 : Floor4 α 1 0 4 6 14 :=
  floor4_step 1 0 4 6 14 0 0 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_6) (fun _ => v1_0_4_5) (fun _ => v0_1_4_6) (by decide)
theorem v1_0_5_5 : Floor4 α 1 0 5 5 14 :=
  floor4_step 1 0 5 5 14 0 0 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_5) (fun _ => v1_0_5_4) (fun _ => v0_1_5_5) (by decide)
theorem v1_0_6_4 : Floor4 α 1 0 6 4 14 :=
  floor4_step 1 0 6 4 14 0 0 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_4) (fun _ => v1_0_6_3) (fun _ => v0_1_6_4) (by decide)
theorem v1_0_7_3 : Floor4 α 1 0 7 3 14 :=
  floor4_step 1 0 7 3 14 0 0 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_3) (fun _ => v1_0_7_2) (fun _ => v0_1_7_3) (by decide)
theorem v1_0_8_2 : Floor4 α 1 0 8 2 15 :=
  floor4_step 1 0 8 2 15 0 0 7 10 12 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_2) (fun _ => v1_0_8_1) (fun _ => v0_1_8_2) (by decide)
theorem v1_0_9_1 : Floor4 α 1 0 9 1 20 :=
  floor4_step 1 0 9 1 20 7 0 10 20 0 (by decide)
    (fun _ => v0_0_9_1) (fun _ => floor_zero _) (fun _ => v1_0_8_1) (fun _ => v1_0_9_0) (fun _ => floor_zero _) (by decide)
theorem v1_0_10_0 : Floor4 α 1 0 10 0 36 :=
  floor4_step 1 0 10 0 36 14 0 20 0 0 (by decide)
    (fun _ => v0_0_10_0) (fun _ => floor_zero _) (fun _ => v1_0_9_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_1_0_9 : Floor4 α 1 1 0 9 36 :=
  floor4_step 1 1 0 9 36 14 20 0 20 0 (by decide)
    (fun _ => v0_1_0_9) (fun _ => v1_0_0_9) (fun _ => floor_zero _) (fun _ => v1_1_0_8) (fun _ => floor_zero _) (by decide)
theorem v1_1_1_8 : Floor4 α 1 1 1 8 20 :=
  floor4_step 1 1 1 8 20 7 10 20 10 0 (by decide)
    (fun _ => v0_1_1_8) (fun _ => v1_0_1_8) (fun _ => v1_1_0_8) (fun _ => v1_1_1_7) (fun _ => floor_zero _) (by decide)
theorem v1_1_2_7 : Floor4 α 1 1 2 7 15 :=
  floor4_step 1 1 2 7 15 0 7 10 7 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_7) (fun _ => v1_1_1_7) (fun _ => v1_1_2_6) (fun _ => v0_2_2_7) (by decide)
theorem v1_1_3_6 : Floor4 α 1 1 3 6 14 :=
  floor4_step 1 1 3 6 14 0 7 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_6) (fun _ => v1_1_2_6) (fun _ => v1_1_3_5) (fun _ => v0_2_3_6) (by decide)
theorem v1_1_4_5 : Floor4 α 1 1 4 5 14 :=
  floor4_step 1 1 4 5 14 0 7 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_5) (fun _ => v1_1_3_5) (fun _ => v1_1_4_4) (fun _ => v0_2_4_5) (by decide)
theorem v1_1_5_4 : Floor4 α 1 1 5 4 14 :=
  floor4_step 1 1 5 4 14 0 7 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_4) (fun _ => v1_1_4_4) (fun _ => v1_1_5_3) (fun _ => v0_2_5_4) (by decide)
theorem v1_1_6_3 : Floor4 α 1 1 6 3 14 :=
  floor4_step 1 1 6 3 14 0 7 7 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_3) (fun _ => v1_1_5_3) (fun _ => v1_1_6_2) (fun _ => v0_2_6_3) (by decide)
theorem v1_1_7_2 : Floor4 α 1 1 7 2 15 :=
  floor4_step 1 1 7 2 15 0 7 7 10 12 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_2) (fun _ => v1_1_6_2) (fun _ => v1_1_7_1) (fun _ => v0_2_7_2) (by decide)
theorem v1_1_8_1 : Floor4 α 1 1 8 1 20 :=
  floor4_step 1 1 8 1 20 7 10 10 20 0 (by decide)
    (fun _ => v0_1_8_1) (fun _ => v1_0_8_1) (fun _ => v1_1_7_1) (fun _ => v1_1_8_0) (fun _ => floor_zero _) (by decide)
theorem v1_1_9_0 : Floor4 α 1 1 9 0 36 :=
  floor4_step 1 1 9 0 36 14 20 20 0 0 (by decide)
    (fun _ => v0_1_9_0) (fun _ => v1_0_9_0) (fun _ => v1_1_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_0_0_8 : Floor4 α 2 0 0 8 27 :=
  floor4_step 2 0 0 8 27 0 0 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_7) (fun _ => v1_1_0_8) (by decide)
theorem v2_0_1_7 : Floor4 α 2 0 1 7 13 :=
  floor4_step 2 0 1 7 13 0 0 13 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_7) (fun _ => v2_0_1_6) (fun _ => v1_1_1_7) (by decide)
theorem v2_0_2_6 : Floor4 α 2 0 2 6 9 :=
  floor4_step 2 0 2 6 9 0 0 5 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_6) (fun _ => v2_0_2_5) (fun _ => v1_1_2_6) (by decide)
theorem v2_0_3_5 : Floor4 α 2 0 3 5 9 :=
  floor4_step 2 0 3 5 9 0 0 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_5) (fun _ => v2_0_3_4) (fun _ => v1_1_3_5) (by decide)
theorem v2_0_4_4 : Floor4 α 2 0 4 4 9 :=
  floor4_step 2 0 4 4 9 0 0 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_4) (fun _ => v2_0_4_3) (fun _ => v1_1_4_4) (by decide)
theorem v2_0_5_3 : Floor4 α 2 0 5 3 9 :=
  floor4_step 2 0 5 3 9 0 0 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_3) (fun _ => v2_0_5_2) (fun _ => v1_1_5_3) (by decide)
theorem v2_0_6_2 : Floor4 α 2 0 6 2 9 :=
  floor4_step 2 0 6 2 9 0 0 4 5 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_2) (fun _ => v2_0_6_1) (fun _ => v1_1_6_2) (by decide)
theorem v2_0_7_1 : Floor4 α 2 0 7 1 13 :=
  floor4_step 2 0 7 1 13 0 0 5 13 10 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_1) (fun _ => v2_0_7_0) (fun _ => v1_1_7_1) (by decide)
theorem v2_0_8_0 : Floor4 α 2 0 8 0 27 :=
  floor4_step 2 0 8 0 27 0 0 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_0) (fun _ => floor_zero _) (fun _ => v1_1_8_0) (by decide)
theorem v2_1_0_7 : Floor4 α 2 1 0 7 27 :=
  floor4_step 2 1 0 7 27 0 13 0 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_7) (fun _ => floor_zero _) (fun _ => v2_1_0_6) (fun _ => v1_2_0_7) (by decide)
theorem v2_1_1_6 : Floor4 α 2 1 1 6 13 :=
  floor4_step 2 1 1 6 13 0 5 13 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_6) (fun _ => v2_1_0_6) (fun _ => v2_1_1_5) (fun _ => v1_2_1_6) (by decide)
theorem v2_1_2_5 : Floor4 α 2 1 2 5 11 :=
  floor4_step 2 1 2 5 11 0 4 5 6 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_5) (fun _ => v2_1_1_5) (fun _ => v2_1_2_4) (fun _ => v1_2_2_5) (by decide)
theorem v2_1_3_4 : Floor4 α 2 1 3 4 12 :=
  floor4_step 2 1 3 4 12 0 4 6 6 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_4) (fun _ => v2_1_2_4) (fun _ => v2_1_3_3) (fun _ => v1_2_3_4) (by decide)
theorem v2_1_4_3 : Floor4 α 2 1 4 3 12 :=
  floor4_step 2 1 4 3 12 0 4 6 6 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_3) (fun _ => v2_1_3_3) (fun _ => v2_1_4_2) (fun _ => v1_2_4_3) (by decide)
theorem v2_1_5_2 : Floor4 α 2 1 5 2 11 :=
  floor4_step 2 1 5 2 11 0 4 6 5 8 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_2) (fun _ => v2_1_4_2) (fun _ => v2_1_5_1) (fun _ => v1_2_5_2) (by decide)
theorem v2_1_6_1 : Floor4 α 2 1 6 1 13 :=
  floor4_step 2 1 6 1 13 0 5 5 13 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_1) (fun _ => v2_1_5_1) (fun _ => v2_1_6_0) (fun _ => v1_2_6_1) (by decide)
theorem v2_1_7_0 : Floor4 α 2 1 7 0 27 :=
  floor4_step 2 1 7 0 27 0 13 13 0 20 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_0) (fun _ => v2_1_6_0) (fun _ => floor_zero _) (fun _ => v1_2_7_0) (by decide)
theorem v3_0_0_6 : Floor4 α 3 0 0 6 18 :=
  floor4_step 3 0 0 6 18 0 0 0 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_5) (fun _ => v2_1_0_6) (by decide)
theorem v3_0_1_5 : Floor4 α 3 0 1 5 7 :=
  floor4_step 3 0 1 5 7 0 0 7 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_5) (fun _ => v3_0_1_4) (fun _ => v2_1_1_5) (by decide)
theorem v3_0_2_4 : Floor4 α 3 0 2 4 10 :=
  floor4_step 3 0 2 4 10 0 0 2 6 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_4) (fun _ => v3_0_2_3) (fun _ => v2_1_2_4) (by decide)
theorem v3_0_3_3 : Floor4 α 3 0 3 3 11 :=
  floor4_step 3 0 3 3 11 0 0 6 6 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_3) (fun _ => v3_0_3_2) (fun _ => v2_1_3_3) (by decide)
theorem v3_0_4_2 : Floor4 α 3 0 4 2 10 :=
  floor4_step 3 0 4 2 10 0 0 6 2 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_2) (fun _ => v3_0_4_1) (fun _ => v2_1_4_2) (by decide)
theorem v3_0_5_1 : Floor4 α 3 0 5 1 7 :=
  floor4_step 3 0 5 1 7 0 0 2 7 5 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_1) (fun _ => v3_0_5_0) (fun _ => v2_1_5_1) (by decide)
theorem v3_0_6_0 : Floor4 α 3 0 6 0 18 :=
  floor4_step 3 0 6 0 18 0 0 7 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_0) (fun _ => floor_zero _) (fun _ => v2_1_6_0) (by decide)
theorem v3_1_0_5 : Floor4 α 3 1 0 5 18 :=
  floor4_step 3 1 0 5 18 0 7 0 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_5) (fun _ => floor_zero _) (fun _ => v3_1_0_4) (fun _ => v2_2_0_5) (by decide)
theorem v3_1_1_4 : Floor4 α 3 1 1 4 11 :=
  floor4_step 3 1 1 4 11 0 2 7 5 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_4) (fun _ => v3_1_0_4) (fun _ => v3_1_1_3) (fun _ => v2_2_1_4) (by decide)
theorem v3_1_2_3 : Floor4 α 3 1 2 3 14 :=
  floor4_step 3 1 2 3 14 0 6 5 7 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_3) (fun _ => v3_1_1_3) (fun _ => v3_1_2_2) (fun _ => v2_2_2_3) (by decide)
theorem v3_1_3_2 : Floor4 α 3 1 3 2 14 :=
  floor4_step 3 1 3 2 14 0 6 7 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_2) (fun _ => v3_1_2_2) (fun _ => v3_1_3_1) (fun _ => v2_2_3_2) (by decide)
theorem v3_1_4_1 : Floor4 α 3 1 4 1 11 :=
  floor4_step 3 1 4 1 11 0 2 5 7 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_1) (fun _ => v3_1_3_1) (fun _ => v3_1_4_0) (fun _ => v2_2_4_1) (by decide)
theorem v3_1_5_0 : Floor4 α 3 1 5 0 18 :=
  floor4_step 3 1 5 0 18 0 7 7 0 13 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_0) (fun _ => v3_1_4_0) (fun _ => floor_zero _) (fun _ => v2_2_5_0) (by decide)
theorem v4_0_0_4 : Floor4 α 4 0 0 4 11 :=
  floor4_step 4 0 0 4 11 0 0 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_3) (fun _ => v3_1_0_4) (by decide)
theorem v4_0_1_3 : Floor4 α 4 0 1 3 8 :=
  floor4_step 4 0 1 3 8 0 0 4 4 5 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_3) (fun _ => v4_0_1_2) (fun _ => v3_1_1_3) (by decide)
theorem v4_0_2_2 : Floor4 α 4 0 2 2 11 :=
  floor4_step 4 0 2 2 11 0 0 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_2) (fun _ => v4_0_2_1) (fun _ => v3_1_2_2) (by decide)
theorem v4_0_3_1 : Floor4 α 4 0 3 1 8 :=
  floor4_step 4 0 3 1 8 0 0 4 4 5 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_1) (fun _ => v4_0_3_0) (fun _ => v3_1_3_1) (by decide)
theorem v4_0_4_0 : Floor4 α 4 0 4 0 11 :=
  floor4_step 4 0 4 0 11 0 0 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_0) (fun _ => floor_zero _) (fun _ => v3_1_4_0) (by decide)
theorem v4_1_0_3 : Floor4 α 4 1 0 3 11 :=
  floor4_step 4 1 0 3 11 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_3) (fun _ => floor_zero _) (fun _ => v4_1_0_2) (fun _ => v3_2_0_3) (by decide)
theorem v4_1_1_2 : Floor4 α 4 1 1 2 11 :=
  floor4_step 4 1 1 2 11 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_2) (fun _ => v4_1_0_2) (fun _ => v4_1_1_1) (fun _ => v3_2_1_2) (by decide)
theorem v4_1_2_1 : Floor4 α 4 1 2 1 11 :=
  floor4_step 4 1 2 1 11 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_1) (fun _ => v4_1_1_1) (fun _ => v4_1_2_0) (fun _ => v3_2_2_1) (by decide)
theorem v4_1_3_0 : Floor4 α 4 1 3 0 11 :=
  floor4_step 4 1 3 0 11 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_0) (fun _ => v4_1_2_0) (fun _ => floor_zero _) (fun _ => v3_2_3_0) (by decide)
theorem v5_0_0_2 : Floor4 α 5 0 0 2 8 :=
  floor4_base 5 0 0 2 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v5_0_1_1 : Floor4 α 5 0 1 1 8 :=
  floor4_base 5 0 1 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v5_0_2_0 : Floor4 α 5 0 2 0 8 :=
  floor4_base 5 0 2 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
end SharpHyperbola.Mixed
