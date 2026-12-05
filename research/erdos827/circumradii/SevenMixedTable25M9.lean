import SevenMixedTable25M8
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_3_2_4 : Floor4 α 0 3 2 4 3 :=
  floor4_step 0 3 2 4 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_4) (fun _ => v0_3_1_4) (fun _ => v0_3_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_3 : Floor4 α 0 3 3 3 3 :=
  floor4_step 0 3 3 3 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_3) (fun _ => v0_3_2_3) (fun _ => v0_3_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_2 : Floor4 α 0 3 4 2 3 :=
  floor4_step 0 3 4 2 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_2) (fun _ => v0_3_3_2) (fun _ => v0_3_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_4 : Floor4 α 0 5 0 4 7 :=
  floor4_step 0 5 0 4 7 0 3 0 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_4) (fun _ => floor_zero _) (fun _ => v0_5_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_3 : Floor4 α 0 5 1 3 6 :=
  floor4_step 0 5 1 3 6 0 2 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_3) (fun _ => v0_5_0_3) (fun _ => v0_5_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_2 : Floor4 α 0 5 2 2 7 :=
  floor4_step 0 5 2 2 7 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_2) (fun _ => v0_5_1_2) (fun _ => v0_5_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_1 : Floor4 α 0 5 3 1 6 :=
  floor4_step 0 5 3 1 6 0 2 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_1) (fun _ => v0_5_2_1) (fun _ => v0_5_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_0 : Floor4 α 0 5 4 0 7 :=
  floor4_step 0 5 4 0 7 0 3 3 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_0) (fun _ => v0_5_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_3 : Floor4 α 0 6 0 3 7 :=
  floor4_step 0 6 0 3 7 0 3 0 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_3) (fun _ => floor_zero _) (fun _ => v0_6_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_2 : Floor4 α 0 6 1 2 7 :=
  floor4_step 0 6 1 2 7 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_2) (fun _ => v0_6_0_2) (fun _ => v0_6_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_1 : Floor4 α 0 6 2 1 7 :=
  floor4_step 0 6 2 1 7 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_1) (fun _ => v0_6_1_1) (fun _ => v0_6_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_0 : Floor4 α 0 6 3 0 7 :=
  floor4_step 0 6 3 0 7 0 3 3 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_0) (fun _ => v0_6_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_2 : Floor4 α 0 7 0 2 7 :=
  floor4_step 0 7 0 2 7 0 3 0 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_2) (fun _ => floor_zero _) (fun _ => v0_7_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_1 : Floor4 α 0 7 1 1 7 :=
  floor4_step 0 7 1 1 7 0 3 3 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_1) (fun _ => v0_7_0_1) (fun _ => v0_7_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_2_0 : Floor4 α 0 7 2 0 7 :=
  floor4_step 0 7 2 0 7 0 3 3 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_2_0) (fun _ => v0_7_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_1 : Floor4 α 0 8 0 1 7 :=
  floor4_step 0 8 0 1 7 0 3 0 3 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_1) (fun _ => floor_zero _) (fun _ => v0_8_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_8_1_0 : Floor4 α 0 8 1 0 7 :=
  floor4_step 0 8 1 0 7 0 3 3 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_1_0) (fun _ => v0_8_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_9_0_0 : Floor4 α 0 9 0 0 7 :=
  floor4_step 0 9 0 0 7 0 3 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_8_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_2 : Floor4 α 1 5 0 2 4 :=
  floor4_step 1 5 0 2 4 0 1 0 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_2) (fun _ => floor_zero _) (fun _ => v1_5_0_1) (fun _ => v0_6_0_2) (by decide)
theorem v1_5_1_1 : Floor4 α 1 5 1 1 4 :=
  floor4_step 1 5 1 1 4 0 1 1 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_1) (fun _ => v1_5_0_1) (fun _ => v1_5_1_0) (fun _ => v0_6_1_1) (by decide)
theorem v1_5_2_0 : Floor4 α 1 5 2 0 4 :=
  floor4_step 1 5 2 0 4 0 1 1 0 3 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_0) (fun _ => v1_5_1_0) (fun _ => floor_zero _) (fun _ => v0_6_2_0) (by decide)
theorem v1_6_0_1 : Floor4 α 1 6 0 1 4 :=
  floor4_step 1 6 0 1 4 0 1 0 1 3 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_1) (fun _ => floor_zero _) (fun _ => v1_6_0_0) (fun _ => v0_7_0_1) (by decide)
theorem v1_6_1_0 : Floor4 α 1 6 1 0 4 :=
  floor4_step 1 6 1 0 4 0 1 1 0 3 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_0) (fun _ => v1_6_0_0) (fun _ => floor_zero _) (fun _ => v0_7_1_0) (by decide)
theorem v1_7_0_0 : Floor4 α 1 7 0 0 4 :=
  floor4_step 1 7 0 0 4 0 1 0 0 3 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_6_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_8_0_0) (by decide)
theorem v2_4_0_1 : Floor4 α 2 4 0 1 1 :=
  floor4_base 2 4 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v2_4_1_0 : Floor4 α 2 4 1 0 1 :=
  floor4_base 2 4 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v2_5_0_0 : Floor4 α 2 5 0 0 1 :=
  floor4_base 2 5 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
