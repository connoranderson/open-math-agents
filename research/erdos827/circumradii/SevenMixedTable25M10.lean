import SevenMixedTable25M9
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_2_0_8 : Floor4 α 0 2 0 8 14 :=
  floor4_step 0 2 0 8 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_8) (fun _ => floor_zero _) (fun _ => v0_2_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_0 : Floor4 α 0 2 8 0 14 :=
  floor4_step 0 2 8 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_0) (fun _ => v0_2_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_7 : Floor4 α 0 3 0 7 14 :=
  floor4_step 0 3 0 7 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_7) (fun _ => floor_zero _) (fun _ => v0_3_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_5 : Floor4 α 0 3 2 5 6 :=
  floor4_step 0 3 2 5 6 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_5) (fun _ => v0_3_1_5) (fun _ => v0_3_2_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_4 : Floor4 α 0 3 3 4 6 :=
  floor4_step 0 3 3 4 6 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_4) (fun _ => v0_3_2_4) (fun _ => v0_3_3_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_3 : Floor4 α 0 3 4 3 6 :=
  floor4_step 0 3 4 3 6 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_3) (fun _ => v0_3_3_3) (fun _ => v0_3_4_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_2 : Floor4 α 0 3 5 2 6 :=
  floor4_step 0 3 5 2 6 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_2) (fun _ => v0_3_4_2) (fun _ => v0_3_5_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_0 : Floor4 α 0 3 7 0 14 :=
  floor4_step 0 3 7 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_0) (fun _ => v0_3_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_6 : Floor4 α 0 4 0 6 14 :=
  floor4_step 0 4 0 6 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_6) (fun _ => floor_zero _) (fun _ => v0_4_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_5 : Floor4 α 0 4 1 5 8 :=
  floor4_step 0 4 1 5 8 0 3 7 4 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_5) (fun _ => v0_4_0_5) (fun _ => v0_4_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_4 : Floor4 α 0 4 2 4 8 :=
  floor4_step 0 4 2 4 8 0 3 4 5 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_4) (fun _ => v0_4_1_4) (fun _ => v0_4_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_3 : Floor4 α 0 4 3 3 9 :=
  floor4_step 0 4 3 3 9 0 3 5 5 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_3) (fun _ => v0_4_2_3) (fun _ => v0_4_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_2 : Floor4 α 0 4 4 2 8 :=
  floor4_step 0 4 4 2 8 0 3 5 4 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_2) (fun _ => v0_4_3_2) (fun _ => v0_4_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_1 : Floor4 α 0 4 5 1 8 :=
  floor4_step 0 4 5 1 8 0 3 4 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_1) (fun _ => v0_4_4_1) (fun _ => v0_4_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_0 : Floor4 α 0 4 6 0 14 :=
  floor4_step 0 4 6 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_0) (fun _ => v0_4_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_5 : Floor4 α 0 5 0 5 14 :=
  floor4_step 0 5 0 5 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_5) (fun _ => floor_zero _) (fun _ => v0_5_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_4 : Floor4 α 0 5 1 4 11 :=
  floor4_step 0 5 1 4 11 0 4 7 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_4) (fun _ => v0_5_0_4) (fun _ => v0_5_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_3 : Floor4 α 0 5 2 3 12 :=
  floor4_step 0 5 2 3 12 0 5 6 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_3) (fun _ => v0_5_1_3) (fun _ => v0_5_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_2 : Floor4 α 0 5 3 2 12 :=
  floor4_step 0 5 3 2 12 0 5 7 6 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_2) (fun _ => v0_5_2_2) (fun _ => v0_5_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_1 : Floor4 α 0 5 4 1 11 :=
  floor4_step 0 5 4 1 11 0 4 6 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_1) (fun _ => v0_5_3_1) (fun _ => v0_5_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_0 : Floor4 α 0 5 5 0 14 :=
  floor4_step 0 5 5 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_0) (fun _ => v0_5_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_4 : Floor4 α 0 6 0 4 14 :=
  floor4_step 0 6 0 4 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_4) (fun _ => floor_zero _) (fun _ => v0_6_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_3 : Floor4 α 0 6 1 3 13 :=
  floor4_step 0 6 1 3 13 0 6 7 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_3) (fun _ => v0_6_0_3) (fun _ => v0_6_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_2 : Floor4 α 0 6 2 2 14 :=
  floor4_step 0 6 2 2 14 0 7 7 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_2) (fun _ => v0_6_1_2) (fun _ => v0_6_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_1 : Floor4 α 0 6 3 1 13 :=
  floor4_step 0 6 3 1 13 0 6 7 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_1) (fun _ => v0_6_2_1) (fun _ => v0_6_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_0 : Floor4 α 0 6 4 0 14 :=
  floor4_step 0 6 4 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_0) (fun _ => v0_6_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_3 : Floor4 α 0 7 0 3 14 :=
  floor4_step 0 7 0 3 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_3) (fun _ => floor_zero _) (fun _ => v0_7_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_2 : Floor4 α 0 7 1 2 14 :=
  floor4_step 0 7 1 2 14 0 7 7 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_2) (fun _ => v0_7_0_2) (fun _ => v0_7_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_1 : Floor4 α 0 7 2 1 14 :=
  floor4_step 0 7 2 1 14 0 7 7 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_1) (fun _ => v0_7_1_1) (fun _ => v0_7_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_3_0 : Floor4 α 0 7 3 0 14 :=
  floor4_step 0 7 3 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_3_0) (fun _ => v0_7_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_2 : Floor4 α 0 8 0 2 14 :=
  floor4_step 0 8 0 2 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_2) (fun _ => floor_zero _) (fun _ => v0_8_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_1 : Floor4 α 0 8 1 1 14 :=
  floor4_step 0 8 1 1 14 0 7 7 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_1) (fun _ => v0_8_0_1) (fun _ => v0_8_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_2_0 : Floor4 α 0 8 2 0 14 :=
  floor4_step 0 8 2 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_2_0) (fun _ => v0_8_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_1 : Floor4 α 0 9 0 1 14 :=
  floor4_step 0 9 0 1 14 0 7 0 7 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_1) (fun _ => floor_zero _) (fun _ => v0_9_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_9_1_0 : Floor4 α 0 9 1 0 14 :=
  floor4_step 0 9 1 0 14 0 7 7 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_1_0) (fun _ => v0_9_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_10_0_0 : Floor4 α 0 10 0 0 14 :=
  floor4_step 0 10 0 0 14 0 7 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_4_0_4 : Floor4 α 1 4 0 4 10 :=
  floor4_step 1 4 0 4 10 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_0_4) (fun _ => floor_zero _) (fun _ => v1_4_0_3) (fun _ => v0_5_0_4) (by decide)
theorem v1_4_1_3 : Floor4 α 1 4 1 3 8 :=
  floor4_step 1 4 1 3 8 0 2 4 4 6 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_3) (fun _ => v1_4_0_3) (fun _ => v1_4_1_2) (fun _ => v0_5_1_3) (by decide)
theorem v1_4_2_2 : Floor4 α 1 4 2 2 10 :=
  floor4_step 1 4 2 2 10 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_2) (fun _ => v1_4_1_2) (fun _ => v1_4_2_1) (fun _ => v0_5_2_2) (by decide)
theorem v1_4_3_1 : Floor4 α 1 4 3 1 8 :=
  floor4_step 1 4 3 1 8 0 2 4 4 6 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_1) (fun _ => v1_4_2_1) (fun _ => v1_4_3_0) (fun _ => v0_5_3_1) (by decide)
theorem v1_4_4_0 : Floor4 α 1 4 4 0 10 :=
  floor4_step 1 4 4 0 10 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_0) (fun _ => v1_4_3_0) (fun _ => floor_zero _) (fun _ => v0_5_4_0) (by decide)
theorem v1_5_0_3 : Floor4 α 1 5 0 3 10 :=
  floor4_step 1 5 0 3 10 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_3) (fun _ => floor_zero _) (fun _ => v1_5_0_2) (fun _ => v0_6_0_3) (by decide)
theorem v1_5_1_2 : Floor4 α 1 5 1 2 10 :=
  floor4_step 1 5 1 2 10 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_2) (fun _ => v1_5_0_2) (fun _ => v1_5_1_1) (fun _ => v0_6_1_2) (by decide)
theorem v1_5_2_1 : Floor4 α 1 5 2 1 10 :=
  floor4_step 1 5 2 1 10 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_1) (fun _ => v1_5_1_1) (fun _ => v1_5_2_0) (fun _ => v0_6_2_1) (by decide)
theorem v1_5_3_0 : Floor4 α 1 5 3 0 10 :=
  floor4_step 1 5 3 0 10 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_0) (fun _ => v1_5_2_0) (fun _ => floor_zero _) (fun _ => v0_6_3_0) (by decide)
theorem v1_6_0_2 : Floor4 α 1 6 0 2 10 :=
  floor4_step 1 6 0 2 10 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_2) (fun _ => floor_zero _) (fun _ => v1_6_0_1) (fun _ => v0_7_0_2) (by decide)
theorem v1_6_1_1 : Floor4 α 1 6 1 1 10 :=
  floor4_step 1 6 1 1 10 0 4 4 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_1) (fun _ => v1_6_0_1) (fun _ => v1_6_1_0) (fun _ => v0_7_1_1) (by decide)
theorem v1_6_2_0 : Floor4 α 1 6 2 0 10 :=
  floor4_step 1 6 2 0 10 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_0) (fun _ => v1_6_1_0) (fun _ => floor_zero _) (fun _ => v0_7_2_0) (by decide)
theorem v1_7_0_1 : Floor4 α 1 7 0 1 10 :=
  floor4_step 1 7 0 1 10 0 4 0 4 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_0_1) (fun _ => floor_zero _) (fun _ => v1_7_0_0) (fun _ => v0_8_0_1) (by decide)
theorem v1_7_1_0 : Floor4 α 1 7 1 0 10 :=
  floor4_step 1 7 1 0 10 0 4 4 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_1_0) (fun _ => v1_7_0_0) (fun _ => floor_zero _) (fun _ => v0_8_1_0) (by decide)
theorem v1_8_0_0 : Floor4 α 1 8 0 0 10 :=
  floor4_step 1 8 0 0 10 0 4 0 0 7 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_9_0_0) (by decide)
theorem v2_4_0_2 : Floor4 α 2 4 0 2 5 :=
  floor4_step 2 4 0 2 5 0 1 0 1 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_2) (fun _ => floor_zero _) (fun _ => v2_4_0_1) (fun _ => v1_5_0_2) (by decide)
theorem v2_4_1_1 : Floor4 α 2 4 1 1 5 :=
  floor4_step 2 4 1 1 5 0 1 1 1 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_1) (fun _ => v2_4_0_1) (fun _ => v2_4_1_0) (fun _ => v1_5_1_1) (by decide)
theorem v2_4_2_0 : Floor4 α 2 4 2 0 5 :=
  floor4_step 2 4 2 0 5 0 1 1 0 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_0) (fun _ => v2_4_1_0) (fun _ => floor_zero _) (fun _ => v1_5_2_0) (by decide)
theorem v2_5_0_1 : Floor4 α 2 5 0 1 5 :=
  floor4_step 2 5 0 1 5 0 1 0 1 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_1) (fun _ => floor_zero _) (fun _ => v2_5_0_0) (fun _ => v1_6_0_1) (by decide)
theorem v2_5_1_0 : Floor4 α 2 5 1 0 5 :=
  floor4_step 2 5 1 0 5 0 1 1 0 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_0) (fun _ => v2_5_0_0) (fun _ => floor_zero _) (fun _ => v1_6_1_0) (by decide)
theorem v2_6_0_0 : Floor4 α 2 6 0 0 5 :=
  floor4_step 2 6 0 0 5 0 1 0 0 4 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_7_0_0) (by decide)
theorem v3_3_0_1 : Floor4 α 3 3 0 1 2 :=
  floor4_base 3 3 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v3_3_1_0 : Floor4 α 3 3 1 0 2 :=
  floor4_base 3 3 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v3_4_0_0 : Floor4 α 3 4 0 0 2 :=
  floor4_base 3 4 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
