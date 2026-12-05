import SevenMixedTable13M12
/-! Definitions for the seven-parameter comparison. -/

namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_13 : Floor4 α 0 0 0 13 74 :=
  floor4_step 0 0 0 13 74 0 0 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_12 : Floor4 α 0 0 1 12 45 :=
  floor4_step 0 0 1 12 45 0 0 45 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_12) (fun _ => v0_0_1_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_11 : Floor4 α 0 0 2 11 37 :=
  floor4_step 0 0 2 11 37 0 0 26 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_11) (fun _ => v0_0_2_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_10 : Floor4 α 0 0 3 10 34 :=
  floor4_step 0 0 3 10 34 0 0 22 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_10) (fun _ => v0_0_3_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_9 : Floor4 α 0 0 4 9 32 :=
  floor4_step 0 0 4 9 32 0 0 20 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_9) (fun _ => v0_0_4_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_8 : Floor4 α 0 0 5 8 31 :=
  floor4_step 0 0 5 8 31 0 0 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_8) (fun _ => v0_0_5_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_7 : Floor4 α 0 0 6 7 31 :=
  floor4_step 0 0 6 7 31 0 0 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_7) (fun _ => v0_0_6_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_6 : Floor4 α 0 0 7 6 31 :=
  floor4_step 0 0 7 6 31 0 0 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_6) (fun _ => v0_0_7_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_5 : Floor4 α 0 0 8 5 31 :=
  floor4_step 0 0 8 5 31 0 0 19 19 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_5) (fun _ => v0_0_8_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_4 : Floor4 α 0 0 9 4 32 :=
  floor4_step 0 0 9 4 32 0 0 19 20 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_4) (fun _ => v0_0_9_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_3 : Floor4 α 0 0 10 3 34 :=
  floor4_step 0 0 10 3 34 0 0 20 22 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_3) (fun _ => v0_0_10_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_2 : Floor4 α 0 0 11 2 37 :=
  floor4_step 0 0 11 2 37 0 0 22 26 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_2) (fun _ => v0_0_11_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_1 : Floor4 α 0 0 12 1 45 :=
  floor4_step 0 0 12 1 45 0 0 26 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_1) (fun _ => v0_0_12_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_0 : Floor4 α 0 0 13 0 74 :=
  floor4_step 0 0 13 0 74 0 0 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_11 : Floor4 α 1 0 0 11 61 :=
  floor4_step 1 0 0 11 61 26 0 0 36 0 (by decide)
    (fun _ => v0_0_0_11) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_10) (fun _ => floor_zero _) (by decide)
theorem v1_0_1_10 : Floor4 α 1 0 1 10 36 :=
  floor4_step 1 0 1 10 36 14 0 36 20 0 (by decide)
    (fun _ => v0_0_1_10) (fun _ => floor_zero _) (fun _ => v1_0_0_10) (fun _ => v1_0_1_9) (fun _ => floor_zero _) (by decide)
theorem v1_0_2_9 : Floor4 α 1 0 2 9 28 :=
  floor4_step 1 0 2 9 28 0 0 20 15 22 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_9) (fun _ => v1_0_2_8) (fun _ => v0_1_2_9) (by decide)
theorem v1_0_3_8 : Floor4 α 1 0 3 8 25 :=
  floor4_step 1 0 3 8 25 0 0 15 14 20 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_8) (fun _ => v1_0_3_7) (fun _ => v0_1_3_8) (by decide)
theorem v1_0_4_7 : Floor4 α 1 0 4 7 24 :=
  floor4_step 1 0 4 7 24 11 0 14 14 0 (by decide)
    (fun _ => v0_0_4_7) (fun _ => floor_zero _) (fun _ => v1_0_3_7) (fun _ => v1_0_4_6) (fun _ => floor_zero _) (by decide)
theorem v1_0_5_6 : Floor4 α 1 0 5 6 24 :=
  floor4_step 1 0 5 6 24 11 0 14 14 0 (by decide)
    (fun _ => v0_0_5_6) (fun _ => floor_zero _) (fun _ => v1_0_4_6) (fun _ => v1_0_5_5) (fun _ => floor_zero _) (by decide)
theorem v1_0_6_5 : Floor4 α 1 0 6 5 24 :=
  floor4_step 1 0 6 5 24 11 0 14 14 0 (by decide)
    (fun _ => v0_0_6_5) (fun _ => floor_zero _) (fun _ => v1_0_5_5) (fun _ => v1_0_6_4) (fun _ => floor_zero _) (by decide)
theorem v1_0_7_4 : Floor4 α 1 0 7 4 24 :=
  floor4_step 1 0 7 4 24 11 0 14 14 0 (by decide)
    (fun _ => v0_0_7_4) (fun _ => floor_zero _) (fun _ => v1_0_6_4) (fun _ => v1_0_7_3) (fun _ => floor_zero _) (by decide)
theorem v1_0_8_3 : Floor4 α 1 0 8 3 25 :=
  floor4_step 1 0 8 3 25 0 0 14 15 20 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_3) (fun _ => v1_0_8_2) (fun _ => v0_1_8_3) (by decide)
theorem v1_0_9_2 : Floor4 α 1 0 9 2 28 :=
  floor4_step 1 0 9 2 28 0 0 15 20 22 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_2) (fun _ => v1_0_9_1) (fun _ => v0_1_9_2) (by decide)
theorem v1_0_10_1 : Floor4 α 1 0 10 1 36 :=
  floor4_step 1 0 10 1 36 14 0 20 36 0 (by decide)
    (fun _ => v0_0_10_1) (fun _ => floor_zero _) (fun _ => v1_0_9_1) (fun _ => v1_0_10_0) (fun _ => floor_zero _) (by decide)
theorem v1_0_11_0 : Floor4 α 1 0 11 0 61 :=
  floor4_step 1 0 11 0 61 26 0 36 0 0 (by decide)
    (fun _ => v0_0_11_0) (fun _ => floor_zero _) (fun _ => v1_0_10_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v2_0_0_9 : Floor4 α 2 0 0 9 49 :=
  floor4_step 2 0 0 9 49 0 0 0 27 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_8) (fun _ => v1_1_0_9) (by decide)
theorem v2_0_1_8 : Floor4 α 2 0 1 8 27 :=
  floor4_step 2 0 1 8 27 0 0 27 13 20 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_8) (fun _ => v2_0_1_7) (fun _ => v1_1_1_8) (by decide)
theorem v2_0_2_7 : Floor4 α 2 0 2 7 19 :=
  floor4_step 2 0 2 7 19 0 0 13 9 15 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_7) (fun _ => v2_0_2_6) (fun _ => v1_1_2_7) (by decide)
theorem v2_0_3_6 : Floor4 α 2 0 3 6 18 :=
  floor4_step 2 0 3 6 18 0 0 9 9 14 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_6) (fun _ => v2_0_3_5) (fun _ => v1_1_3_6) (by decide)
theorem v2_0_4_5 : Floor4 α 2 0 4 5 18 :=
  floor4_step 2 0 4 5 18 0 0 9 9 14 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_5) (fun _ => v2_0_4_4) (fun _ => v1_1_4_5) (by decide)
theorem v2_0_5_4 : Floor4 α 2 0 5 4 18 :=
  floor4_step 2 0 5 4 18 0 0 9 9 14 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_4) (fun _ => v2_0_5_3) (fun _ => v1_1_5_4) (by decide)
theorem v2_0_6_3 : Floor4 α 2 0 6 3 18 :=
  floor4_step 2 0 6 3 18 0 0 9 9 14 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_3) (fun _ => v2_0_6_2) (fun _ => v1_1_6_3) (by decide)
theorem v2_0_7_2 : Floor4 α 2 0 7 2 19 :=
  floor4_step 2 0 7 2 19 0 0 9 13 15 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_2) (fun _ => v2_0_7_1) (fun _ => v1_1_7_2) (by decide)
theorem v2_0_8_1 : Floor4 α 2 0 8 1 27 :=
  floor4_step 2 0 8 1 27 0 0 13 27 20 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_1) (fun _ => v2_0_8_0) (fun _ => v1_1_8_1) (by decide)
theorem v2_0_9_0 : Floor4 α 2 0 9 0 49 :=
  floor4_step 2 0 9 0 49 0 0 27 0 36 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_0) (fun _ => floor_zero _) (fun _ => v1_1_9_0) (by decide)
theorem v3_0_0_7 : Floor4 α 3 0 0 7 36 :=
  floor4_step 3 0 0 7 36 0 0 0 18 27 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_6) (fun _ => v2_1_0_7) (by decide)
theorem v3_0_1_6 : Floor4 α 3 0 1 6 18 :=
  floor4_step 3 0 1 6 18 0 0 18 7 13 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_6) (fun _ => v3_0_1_5) (fun _ => v2_1_1_6) (by decide)
theorem v3_0_2_5 : Floor4 α 3 0 2 5 17 :=
  floor4_step 3 0 2 5 17 0 0 7 10 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_5) (fun _ => v3_0_2_4) (fun _ => v2_1_2_5) (by decide)
theorem v3_0_3_4 : Floor4 α 3 0 3 4 19 :=
  floor4_step 3 0 3 4 19 0 0 10 11 12 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_4) (fun _ => v3_0_3_3) (fun _ => v2_1_3_4) (by decide)
theorem v3_0_4_3 : Floor4 α 3 0 4 3 19 :=
  floor4_step 3 0 4 3 19 0 0 11 10 12 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_3) (fun _ => v3_0_4_2) (fun _ => v2_1_4_3) (by decide)
theorem v3_0_5_2 : Floor4 α 3 0 5 2 17 :=
  floor4_step 3 0 5 2 17 0 0 10 7 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_2) (fun _ => v3_0_5_1) (fun _ => v2_1_5_2) (by decide)
theorem v3_0_6_1 : Floor4 α 3 0 6 1 18 :=
  floor4_step 3 0 6 1 18 0 0 7 18 13 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_1) (fun _ => v3_0_6_0) (fun _ => v2_1_6_1) (by decide)
theorem v3_0_7_0 : Floor4 α 3 0 7 0 36 :=
  floor4_step 3 0 7 0 36 0 0 18 0 27 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_0) (fun _ => floor_zero _) (fun _ => v2_1_7_0) (by decide)
theorem v4_0_0_5 : Floor4 α 4 0 0 5 25 :=
  floor4_step 4 0 0 5 25 0 0 0 11 18 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_4) (fun _ => v3_1_0_5) (by decide)
theorem v4_0_1_4 : Floor4 α 4 0 1 4 17 :=
  floor4_step 4 0 1 4 17 0 0 11 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_4) (fun _ => v4_0_1_3) (fun _ => v3_1_1_4) (by decide)
theorem v4_0_2_3 : Floor4 α 4 0 2 3 21 :=
  floor4_step 4 0 2 3 21 0 0 8 11 14 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_3) (fun _ => v4_0_2_2) (fun _ => v3_1_2_3) (by decide)
theorem v4_0_3_2 : Floor4 α 4 0 3 2 21 :=
  floor4_step 4 0 3 2 21 0 0 11 8 14 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_2) (fun _ => v4_0_3_1) (fun _ => v3_1_3_2) (by decide)
theorem v4_0_4_1 : Floor4 α 4 0 4 1 17 :=
  floor4_step 4 0 4 1 17 0 0 8 11 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_1) (fun _ => v4_0_4_0) (fun _ => v3_1_4_1) (by decide)
theorem v4_0_5_0 : Floor4 α 4 0 5 0 25 :=
  floor4_step 4 0 5 0 25 0 0 11 0 18 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_0) (fun _ => floor_zero _) (fun _ => v3_1_5_0) (by decide)
theorem v5_0_0_3 : Floor4 α 5 0 0 3 17 :=
  floor4_step 5 0 0 3 17 0 0 0 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_2) (fun _ => v4_1_0_3) (by decide)
theorem v5_0_1_2 : Floor4 α 5 0 1 2 17 :=
  floor4_step 5 0 1 2 17 0 0 8 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_2) (fun _ => v5_0_1_1) (fun _ => v4_1_1_2) (by decide)
theorem v5_0_2_1 : Floor4 α 5 0 2 1 17 :=
  floor4_step 5 0 2 1 17 0 0 8 8 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_1) (fun _ => v5_0_2_0) (fun _ => v4_1_2_1) (by decide)
theorem v5_0_3_0 : Floor4 α 5 0 3 0 17 :=
  floor4_step 5 0 3 0 17 0 0 8 0 11 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_0) (fun _ => floor_zero _) (fun _ => v4_1_3_0) (by decide)
theorem v6_0_0_1 : Floor4 α 6 0 0 1 16 :=
  floor4_base 6 0 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v6_0_1_0 : Floor4 α 6 0 1 0 16 :=
  floor4_base 6 0 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
end SharpHyperbola.Mixed
