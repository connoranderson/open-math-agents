import SevenMixedTable34M15
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_12_0_4 : Floor4 α 0 12 0 4 254 :=
  floor4_step 0 12 0 4 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_0_4) (fun _ => floor_zero _) (fun _ => v0_12_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_12_1_3 : Floor4 α 0 12 1 3 250 :=
  floor4_step 0 12 1 3 250 0 171 174 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_1_3) (fun _ => v0_12_0_3) (fun _ => v0_12_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_12_2_2 : Floor4 α 0 12 2 2 254 :=
  floor4_step 0 12 2 2 254 0 174 174 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_2_2) (fun _ => v0_12_1_2) (fun _ => v0_12_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_12_3_1 : Floor4 α 0 12 3 1 250 :=
  floor4_step 0 12 3 1 250 0 171 174 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_3_1) (fun _ => v0_12_2_1) (fun _ => v0_12_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_12_4_0 : Floor4 α 0 12 4 0 254 :=
  floor4_step 0 12 4 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_4_0) (fun _ => v0_12_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_13_0_3 : Floor4 α 0 13 0 3 254 :=
  floor4_step 0 13 0 3 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_0_3) (fun _ => floor_zero _) (fun _ => v0_13_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_13_1_2 : Floor4 α 0 13 1 2 254 :=
  floor4_step 0 13 1 2 254 0 174 174 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_1_2) (fun _ => v0_13_0_2) (fun _ => v0_13_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_13_2_1 : Floor4 α 0 13 2 1 254 :=
  floor4_step 0 13 2 1 254 0 174 174 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_2_1) (fun _ => v0_13_1_1) (fun _ => v0_13_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_13_3_0 : Floor4 α 0 13 3 0 254 :=
  floor4_step 0 13 3 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_3_0) (fun _ => v0_13_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_14_0_2 : Floor4 α 0 14 0 2 254 :=
  floor4_step 0 14 0 2 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_13_0_2) (fun _ => floor_zero _) (fun _ => v0_14_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_14_1_1 : Floor4 α 0 14 1 1 254 :=
  floor4_step 0 14 1 1 254 0 174 174 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_13_1_1) (fun _ => v0_14_0_1) (fun _ => v0_14_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_14_2_0 : Floor4 α 0 14 2 0 254 :=
  floor4_step 0 14 2 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_13_2_0) (fun _ => v0_14_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_15_0_1 : Floor4 α 0 15 0 1 254 :=
  floor4_step 0 15 0 1 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_14_0_1) (fun _ => floor_zero _) (fun _ => v0_15_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_15_1_0 : Floor4 α 0 15 1 0 254 :=
  floor4_step 0 15 1 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_14_1_0) (fun _ => v0_15_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_16_0_0 : Floor4 α 0 16 0 0 254 :=
  floor4_step 0 16 0 0 254 0 174 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_15_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_12_0_2 : Floor4 α 1 12 0 2 224 :=
  floor4_step 1 12 0 2 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_11_0_2) (fun _ => floor_zero _) (fun _ => v1_12_0_1) (fun _ => v0_13_0_2) (by decide)
theorem v1_12_1_1 : Floor4 α 1 12 1 1 224 :=
  floor4_step 1 12 1 1 224 0 151 151 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_11_1_1) (fun _ => v1_12_0_1) (fun _ => v1_12_1_0) (fun _ => v0_13_1_1) (by decide)
theorem v1_12_2_0 : Floor4 α 1 12 2 0 224 :=
  floor4_step 1 12 2 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_11_2_0) (fun _ => v1_12_1_0) (fun _ => floor_zero _) (fun _ => v0_13_2_0) (by decide)
theorem v1_13_0_1 : Floor4 α 1 13 0 1 224 :=
  floor4_step 1 13 0 1 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_12_0_1) (fun _ => floor_zero _) (fun _ => v1_13_0_0) (fun _ => v0_14_0_1) (by decide)
theorem v1_13_1_0 : Floor4 α 1 13 1 0 224 :=
  floor4_step 1 13 1 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_12_1_0) (fun _ => v1_13_0_0) (fun _ => floor_zero _) (fun _ => v0_14_1_0) (by decide)
theorem v1_14_0_0 : Floor4 α 1 14 0 0 224 :=
  floor4_step 1 14 0 0 224 0 151 0 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_13_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_15_0_0) (by decide)
theorem v2_12_0_0 : Floor4 α 2 12 0 0 197 :=
  floor4_step 2 12 0 0 197 0 130 0 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_11_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_13_0_0) (by decide)
end SharpHyperbola.Mixed
