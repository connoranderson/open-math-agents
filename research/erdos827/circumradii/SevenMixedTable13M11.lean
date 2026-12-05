import SevenMixedTable13M10
/-! Definitions for the seven-parameter comparison. -/

namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_11 : Floor4 α 0 0 0 11 26 :=
  floor4_step 0 0 0 11 26 0 0 0 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_10 : Floor4 α 0 0 1 10 14 :=
  floor4_step 0 0 1 10 14 0 0 14 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_10) (fun _ => v0_0_1_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_9 : Floor4 α 0 0 2 9 12 :=
  floor4_step 0 0 2 9 12 0 0 7 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_9) (fun _ => v0_0_2_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_8 : Floor4 α 0 0 3 8 11 :=
  floor4_step 0 0 3 8 11 0 0 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_8) (fun _ => v0_0_3_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_7 : Floor4 α 0 0 4 7 11 :=
  floor4_step 0 0 4 7 11 0 0 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_7) (fun _ => v0_0_4_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_6 : Floor4 α 0 0 5 6 11 :=
  floor4_step 0 0 5 6 11 0 0 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_6) (fun _ => v0_0_5_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_5 : Floor4 α 0 0 6 5 11 :=
  floor4_step 0 0 6 5 11 0 0 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_5) (fun _ => v0_0_6_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_4 : Floor4 α 0 0 7 4 11 :=
  floor4_step 0 0 7 4 11 0 0 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_4) (fun _ => v0_0_7_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_3 : Floor4 α 0 0 8 3 11 :=
  floor4_step 0 0 8 3 11 0 0 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_3) (fun _ => v0_0_8_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_2 : Floor4 α 0 0 9 2 12 :=
  floor4_step 0 0 9 2 12 0 0 6 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_2) (fun _ => v0_0_9_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_1 : Floor4 α 0 0 10 1 14 :=
  floor4_step 0 0 10 1 14 0 0 7 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_1) (fun _ => v0_0_10_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_0 : Floor4 α 0 0 11 0 26 :=
  floor4_step 0 0 11 0 26 0 0 14 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_9 : Floor4 α 0 1 1 9 14 :=
  floor4_step 0 1 1 9 14 0 7 14 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_9) (fun _ => v0_1_0_9) (fun _ => v0_1_1_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_8 : Floor4 α 0 1 2 8 12 :=
  floor4_step 0 1 2 8 12 0 6 7 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_8) (fun _ => v0_1_1_8) (fun _ => v0_1_2_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_7 : Floor4 α 0 1 3 7 11 :=
  floor4_step 0 1 3 7 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_7) (fun _ => v0_1_2_7) (fun _ => v0_1_3_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_6 : Floor4 α 0 1 4 6 11 :=
  floor4_step 0 1 4 6 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_6) (fun _ => v0_1_3_6) (fun _ => v0_1_4_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_5 : Floor4 α 0 1 5 5 11 :=
  floor4_step 0 1 5 5 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_5) (fun _ => v0_1_4_5) (fun _ => v0_1_5_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_4 : Floor4 α 0 1 6 4 11 :=
  floor4_step 0 1 6 4 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_4) (fun _ => v0_1_5_4) (fun _ => v0_1_6_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_3 : Floor4 α 0 1 7 3 11 :=
  floor4_step 0 1 7 3 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_3) (fun _ => v0_1_6_3) (fun _ => v0_1_7_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_2 : Floor4 α 0 1 8 2 12 :=
  floor4_step 0 1 8 2 12 0 6 6 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_2) (fun _ => v0_1_7_2) (fun _ => v0_1_8_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_1 : Floor4 α 0 1 9 1 14 :=
  floor4_step 0 1 9 1 14 0 7 7 14 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_1) (fun _ => v0_1_8_1) (fun _ => v0_1_9_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_7 : Floor4 α 0 2 2 7 12 :=
  floor4_step 0 2 2 7 12 0 6 7 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_7) (fun _ => v0_2_1_7) (fun _ => v0_2_2_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_6 : Floor4 α 0 2 3 6 11 :=
  floor4_step 0 2 3 6 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_6) (fun _ => v0_2_2_6) (fun _ => v0_2_3_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_5 : Floor4 α 0 2 4 5 11 :=
  floor4_step 0 2 4 5 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_5) (fun _ => v0_2_3_5) (fun _ => v0_2_4_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_4 : Floor4 α 0 2 5 4 11 :=
  floor4_step 0 2 5 4 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_4) (fun _ => v0_2_4_4) (fun _ => v0_2_5_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_3 : Floor4 α 0 2 6 3 11 :=
  floor4_step 0 2 6 3 11 0 6 6 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_3) (fun _ => v0_2_5_3) (fun _ => v0_2_6_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_2 : Floor4 α 0 2 7 2 12 :=
  floor4_step 0 2 7 2 12 0 6 6 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_2) (fun _ => v0_2_6_2) (fun _ => v0_2_7_1) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_9 : Floor4 α 1 0 0 9 20 :=
  floor4_step 1 0 0 9 20 7 0 0 10 0 (by decide)
    (fun _ => v0_0_0_9) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_8) (fun _ => floor_zero _) (by decide)
theorem v1_0_1_8 : Floor4 α 1 0 1 8 10 :=
  floor4_step 1 0 1 8 10 0 0 10 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_8) (fun _ => v1_0_1_7) (fun _ => v0_1_1_8) (by decide)
theorem v1_0_2_7 : Floor4 α 1 0 2 7 7 :=
  floor4_step 1 0 2 7 7 3 0 4 3 0 (by decide)
    (fun _ => v0_0_2_7) (fun _ => floor_zero _) (fun _ => v1_0_1_7) (fun _ => v1_0_2_6) (fun _ => floor_zero _) (by decide)
theorem v1_0_3_6 : Floor4 α 1 0 3 6 7 :=
  floor4_step 1 0 3 6 7 0 0 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_6) (fun _ => v1_0_3_5) (fun _ => v0_1_3_6) (by decide)
theorem v1_0_4_5 : Floor4 α 1 0 4 5 7 :=
  floor4_step 1 0 4 5 7 0 0 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_5) (fun _ => v1_0_4_4) (fun _ => v0_1_4_5) (by decide)
theorem v1_0_5_4 : Floor4 α 1 0 5 4 7 :=
  floor4_step 1 0 5 4 7 0 0 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_4) (fun _ => v1_0_5_3) (fun _ => v0_1_5_4) (by decide)
theorem v1_0_6_3 : Floor4 α 1 0 6 3 7 :=
  floor4_step 1 0 6 3 7 0 0 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_3) (fun _ => v1_0_6_2) (fun _ => v0_1_6_3) (by decide)
theorem v1_0_7_2 : Floor4 α 1 0 7 2 7 :=
  floor4_step 1 0 7 2 7 3 0 3 4 0 (by decide)
    (fun _ => v0_0_7_2) (fun _ => floor_zero _) (fun _ => v1_0_6_2) (fun _ => v1_0_7_1) (fun _ => floor_zero _) (by decide)
theorem v1_0_8_1 : Floor4 α 1 0 8 1 10 :=
  floor4_step 1 0 8 1 10 0 0 4 10 7 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_1) (fun _ => v1_0_8_0) (fun _ => v0_1_8_1) (by decide)
theorem v1_0_9_0 : Floor4 α 1 0 9 0 20 :=
  floor4_step 1 0 9 0 20 7 0 10 0 0 (by decide)
    (fun _ => v0_0_9_0) (fun _ => floor_zero _) (fun _ => v1_0_8_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_1_0_8 : Floor4 α 1 1 0 8 20 :=
  floor4_step 1 1 0 8 20 7 10 0 10 0 (by decide)
    (fun _ => v0_1_0_8) (fun _ => v1_0_0_8) (fun _ => floor_zero _) (fun _ => v1_1_0_7) (fun _ => floor_zero _) (by decide)
theorem v1_1_1_7 : Floor4 α 1 1 1 7 10 :=
  floor4_step 1 1 1 7 10 0 4 10 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_1_7) (fun _ => v1_1_0_7) (fun _ => v1_1_1_6) (fun _ => v0_2_1_7) (by decide)
theorem v1_1_2_6 : Floor4 α 1 1 2 6 7 :=
  floor4_step 1 1 2 6 7 3 3 4 3 0 (by decide)
    (fun _ => v0_1_2_6) (fun _ => v1_0_2_6) (fun _ => v1_1_1_6) (fun _ => v1_1_2_5) (fun _ => floor_zero _) (by decide)
theorem v1_1_3_5 : Floor4 α 1 1 3 5 7 :=
  floor4_step 1 1 3 5 7 0 3 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_5) (fun _ => v1_1_2_5) (fun _ => v1_1_3_4) (fun _ => v0_2_3_5) (by decide)
theorem v1_1_4_4 : Floor4 α 1 1 4 4 7 :=
  floor4_step 1 1 4 4 7 0 3 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_4) (fun _ => v1_1_3_4) (fun _ => v1_1_4_3) (fun _ => v0_2_4_4) (by decide)
theorem v1_1_5_3 : Floor4 α 1 1 5 3 7 :=
  floor4_step 1 1 5 3 7 0 3 3 3 6 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_3) (fun _ => v1_1_4_3) (fun _ => v1_1_5_2) (fun _ => v0_2_5_3) (by decide)
theorem v1_1_6_2 : Floor4 α 1 1 6 2 7 :=
  floor4_step 1 1 6 2 7 3 3 3 4 0 (by decide)
    (fun _ => v0_1_6_2) (fun _ => v1_0_6_2) (fun _ => v1_1_5_2) (fun _ => v1_1_6_1) (fun _ => floor_zero _) (by decide)
theorem v1_1_7_1 : Floor4 α 1 1 7 1 10 :=
  floor4_step 1 1 7 1 10 0 4 4 10 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_1) (fun _ => v1_1_6_1) (fun _ => v1_1_7_0) (fun _ => v0_2_7_1) (by decide)
theorem v1_1_8_0 : Floor4 α 1 1 8 0 20 :=
  floor4_step 1 1 8 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_1_8_0) (fun _ => v1_0_8_0) (fun _ => v1_1_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_2_0_7 : Floor4 α 1 2 0 7 20 :=
  floor4_step 1 2 0 7 20 7 10 0 10 0 (by decide)
    (fun _ => v0_2_0_7) (fun _ => v1_1_0_7) (fun _ => floor_zero _) (fun _ => v1_2_0_6) (fun _ => floor_zero _) (by decide)
theorem v1_2_1_6 : Floor4 α 1 2 1 6 10 :=
  floor4_step 1 2 1 6 10 0 4 10 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_1_6) (fun _ => v1_2_0_6) (fun _ => v1_2_1_5) (fun _ => v0_3_1_6) (by decide)
theorem v1_2_2_5 : Floor4 α 1 2 2 5 8 :=
  floor4_step 1 2 2 5 8 3 3 4 4 0 (by decide)
    (fun _ => v0_2_2_5) (fun _ => v1_1_2_5) (fun _ => v1_2_1_5) (fun _ => v1_2_2_4) (fun _ => floor_zero _) (by decide)
theorem v1_2_3_4 : Floor4 α 1 2 3 4 8 :=
  floor4_step 1 2 3 4 8 3 3 4 4 0 (by decide)
    (fun _ => v0_2_3_4) (fun _ => v1_1_3_4) (fun _ => v1_2_2_4) (fun _ => v1_2_3_3) (fun _ => floor_zero _) (by decide)
theorem v1_2_4_3 : Floor4 α 1 2 4 3 8 :=
  floor4_step 1 2 4 3 8 3 3 4 4 0 (by decide)
    (fun _ => v0_2_4_3) (fun _ => v1_1_4_3) (fun _ => v1_2_3_3) (fun _ => v1_2_4_2) (fun _ => floor_zero _) (by decide)
theorem v1_2_5_2 : Floor4 α 1 2 5 2 8 :=
  floor4_step 1 2 5 2 8 3 3 4 4 0 (by decide)
    (fun _ => v0_2_5_2) (fun _ => v1_1_5_2) (fun _ => v1_2_4_2) (fun _ => v1_2_5_1) (fun _ => floor_zero _) (by decide)
theorem v1_2_6_1 : Floor4 α 1 2 6 1 10 :=
  floor4_step 1 2 6 1 10 0 4 4 10 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_1) (fun _ => v1_2_5_1) (fun _ => v1_2_6_0) (fun _ => v0_3_6_1) (by decide)
theorem v1_2_7_0 : Floor4 α 1 2 7 0 20 :=
  floor4_step 1 2 7 0 20 7 10 10 0 0 (by decide)
    (fun _ => v0_2_7_0) (fun _ => v1_1_7_0) (fun _ => v1_2_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_0_0_7 : Floor4 α 2 0 0 7 13 :=
  floor4_step 2 0 0 7 13 0 0 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_6) (fun _ => v1_1_0_7) (by decide)
theorem v2_0_1_6 : Floor4 α 2 0 1 6 5 :=
  floor4_step 2 0 1 6 5 0 0 5 1 4 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_6) (fun _ => v2_0_1_5) (fun _ => v1_1_1_6) (by decide)
theorem v2_0_2_5 : Floor4 α 2 0 2 5 4 :=
  floor4_step 2 0 2 5 4 0 0 1 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_5) (fun _ => v2_0_2_4) (fun _ => v1_1_2_5) (by decide)
theorem v2_0_3_4 : Floor4 α 2 0 3 4 4 :=
  floor4_step 2 0 3 4 4 0 0 1 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_4) (fun _ => v2_0_3_3) (fun _ => v1_1_3_4) (by decide)
theorem v2_0_4_3 : Floor4 α 2 0 4 3 4 :=
  floor4_step 2 0 4 3 4 0 0 1 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_3) (fun _ => v2_0_4_2) (fun _ => v1_1_4_3) (by decide)
theorem v2_0_5_2 : Floor4 α 2 0 5 2 4 :=
  floor4_step 2 0 5 2 4 0 0 1 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_2) (fun _ => v2_0_5_1) (fun _ => v1_1_5_2) (by decide)
theorem v2_0_6_1 : Floor4 α 2 0 6 1 5 :=
  floor4_step 2 0 6 1 5 0 0 1 5 4 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_1) (fun _ => v2_0_6_0) (fun _ => v1_1_6_1) (by decide)
theorem v2_0_7_0 : Floor4 α 2 0 7 0 13 :=
  floor4_step 2 0 7 0 13 0 0 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_0) (fun _ => floor_zero _) (fun _ => v1_1_7_0) (by decide)
theorem v2_1_0_6 : Floor4 α 2 1 0 6 13 :=
  floor4_step 2 1 0 6 13 0 5 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_6) (fun _ => floor_zero _) (fun _ => v2_1_0_5) (fun _ => v1_2_0_6) (by decide)
theorem v2_1_1_5 : Floor4 α 2 1 1 5 5 :=
  floor4_step 2 1 1 5 5 0 1 5 1 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_5) (fun _ => v2_1_0_5) (fun _ => v2_1_1_4) (fun _ => v1_2_1_5) (by decide)
theorem v2_1_2_4 : Floor4 α 2 1 2 4 6 :=
  floor4_step 2 1 2 4 6 0 1 1 3 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_4) (fun _ => v2_1_1_4) (fun _ => v2_1_2_3) (fun _ => v1_2_2_4) (by decide)
theorem v2_1_3_3 : Floor4 α 2 1 3 3 6 :=
  floor4_step 2 1 3 3 6 1 1 3 3 0 (by decide)
    (fun _ => v1_1_3_3) (fun _ => v2_0_3_3) (fun _ => v2_1_2_3) (fun _ => v2_1_3_2) (fun _ => floor_zero _) (by decide)
theorem v2_1_4_2 : Floor4 α 2 1 4 2 6 :=
  floor4_step 2 1 4 2 6 0 1 3 1 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_2) (fun _ => v2_1_3_2) (fun _ => v2_1_4_1) (fun _ => v1_2_4_2) (by decide)
theorem v2_1_5_1 : Floor4 α 2 1 5 1 5 :=
  floor4_step 2 1 5 1 5 0 1 1 5 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_1) (fun _ => v2_1_4_1) (fun _ => v2_1_5_0) (fun _ => v1_2_5_1) (by decide)
theorem v2_1_6_0 : Floor4 α 2 1 6 0 13 :=
  floor4_step 2 1 6 0 13 0 5 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_0) (fun _ => v2_1_5_0) (fun _ => floor_zero _) (fun _ => v1_2_6_0) (by decide)
theorem v2_2_0_5 : Floor4 α 2 2 0 5 13 :=
  floor4_step 2 2 0 5 13 0 5 0 5 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_5) (fun _ => floor_zero _) (fun _ => v2_2_0_4) (fun _ => v1_3_0_5) (by decide)
theorem v2_2_1_4 : Floor4 α 2 2 1 4 7 :=
  floor4_step 2 2 1 4 7 0 1 5 3 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_4) (fun _ => v2_2_0_4) (fun _ => v2_2_1_3) (fun _ => v1_3_1_4) (by decide)
theorem v2_2_2_3 : Floor4 α 2 2 2 3 10 :=
  floor4_step 2 2 2 3 10 0 3 3 5 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_3) (fun _ => v2_2_1_3) (fun _ => v2_2_2_2) (fun _ => v1_3_2_3) (by decide)
theorem v2_2_3_2 : Floor4 α 2 2 3 2 10 :=
  floor4_step 2 2 3 2 10 0 3 5 3 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_2) (fun _ => v2_2_2_2) (fun _ => v2_2_3_1) (fun _ => v1_3_3_2) (by decide)
theorem v2_2_4_1 : Floor4 α 2 2 4 1 7 :=
  floor4_step 2 2 4 1 7 0 1 3 5 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_1) (fun _ => v2_2_3_1) (fun _ => v2_2_4_0) (fun _ => v1_3_4_1) (by decide)
theorem v2_2_5_0 : Floor4 α 2 2 5 0 13 :=
  floor4_step 2 2 5 0 13 0 5 5 0 10 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_0) (fun _ => v2_2_4_0) (fun _ => floor_zero _) (fun _ => v1_3_5_0) (by decide)
theorem v3_0_0_5 : Floor4 α 3 0 0 5 7 :=
  floor4_step 3 0 0 5 7 0 0 0 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_4) (fun _ => v2_1_0_5) (by decide)
theorem v3_0_1_4 : Floor4 α 3 0 1 4 2 :=
  floor4_step 3 0 1 4 2 0 0 2 0 1 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_4) (fun _ => floor_zero _) (fun _ => v2_1_1_4) (by decide)
theorem v3_0_2_3 : Floor4 α 3 0 2 3 6 :=
  floor4_special23
theorem v3_0_3_2 : Floor4 α 3 0 3 2 6 :=
  floor4_special32
theorem v3_0_4_1 : Floor4 α 3 0 4 1 2 :=
  floor4_step 3 0 4 1 2 0 0 0 2 1 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_0) (fun _ => v2_1_4_1) (by decide)
theorem v3_0_5_0 : Floor4 α 3 0 5 0 7 :=
  floor4_step 3 0 5 0 7 0 0 2 0 5 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_0) (fun _ => floor_zero _) (fun _ => v2_1_5_0) (by decide)
theorem v3_1_0_4 : Floor4 α 3 1 0 4 7 :=
  floor4_step 3 1 0 4 7 0 2 0 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_4) (fun _ => floor_zero _) (fun _ => v3_1_0_3) (fun _ => v2_2_0_4) (by decide)
theorem v3_1_1_3 : Floor4 α 3 1 1 3 5 :=
  floor4_step 3 1 1 3 5 0 0 2 2 3 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_1_0_3) (fun _ => v3_1_1_2) (fun _ => v2_2_1_3) (by decide)
theorem v3_1_2_2 : Floor4 α 3 1 2 2 7 :=
  floor4_step 3 1 2 2 7 0 2 2 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_2) (fun _ => v3_1_1_2) (fun _ => v3_1_2_1) (fun _ => v2_2_2_2) (by decide)
theorem v3_1_3_1 : Floor4 α 3 1 3 1 5 :=
  floor4_step 3 1 3 1 5 0 0 2 2 3 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_1_2_1) (fun _ => v3_1_3_0) (fun _ => v2_2_3_1) (by decide)
theorem v3_1_4_0 : Floor4 α 3 1 4 0 7 :=
  floor4_step 3 1 4 0 7 0 2 2 0 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_0) (fun _ => v3_1_3_0) (fun _ => floor_zero _) (fun _ => v2_2_4_0) (by decide)
theorem v3_2_0_3 : Floor4 α 3 2 0 3 7 :=
  floor4_step 3 2 0 3 7 0 2 0 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_3) (fun _ => floor_zero _) (fun _ => v3_2_0_2) (fun _ => v2_3_0_3) (by decide)
theorem v3_2_1_2 : Floor4 α 3 2 1 2 7 :=
  floor4_step 3 2 1 2 7 0 2 2 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_2) (fun _ => v3_2_0_2) (fun _ => v3_2_1_1) (fun _ => v2_3_1_2) (by decide)
theorem v3_2_2_1 : Floor4 α 3 2 2 1 7 :=
  floor4_step 3 2 2 1 7 0 2 2 2 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_1) (fun _ => v3_2_1_1) (fun _ => v3_2_2_0) (fun _ => v2_3_2_1) (by decide)
theorem v3_2_3_0 : Floor4 α 3 2 3 0 7 :=
  floor4_step 3 2 3 0 7 0 2 2 0 5 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_0) (fun _ => v3_2_2_0) (fun _ => floor_zero _) (fun _ => v2_3_3_0) (by decide)
theorem v4_0_0_3 : Floor4 α 4 0 0 3 4 :=
  floor4_base 4 0 0 3 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v4_0_1_2 : Floor4 α 4 0 1 2 4 :=
  floor4_base 4 0 1 2 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v4_0_2_1 : Floor4 α 4 0 2 1 4 :=
  floor4_base 4 0 2 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v4_0_3_0 : Floor4 α 4 0 3 0 4 :=
  floor4_base 4 0 3 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v4_1_0_2 : Floor4 α 4 1 0 2 4 :=
  floor4_base 4 1 0 2 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v4_1_1_1 : Floor4 α 4 1 1 1 4 :=
  floor4_base 4 1 1 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v4_1_2_0 : Floor4 α 4 1 2 0 4 :=
  floor4_base 4 1 2 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
end SharpHyperbola.Mixed
