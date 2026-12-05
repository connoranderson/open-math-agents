import SevenMixedTable27M14
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_11_0_4 : Floor4 α 0 11 0 4 174 :=
  floor4_step 0 11 0 4 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_0_4) (fun _ => floor_zero _) (fun _ => v0_11_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_11_1_3 : Floor4 α 0 11 1 3 171 :=
  floor4_step 0 11 1 3 171 0 113 116 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_1_3) (fun _ => v0_11_0_3) (fun _ => v0_11_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_11_2_2 : Floor4 α 0 11 2 2 174 :=
  floor4_step 0 11 2 2 174 0 116 116 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_2_2) (fun _ => v0_11_1_2) (fun _ => v0_11_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_11_3_1 : Floor4 α 0 11 3 1 171 :=
  floor4_step 0 11 3 1 171 0 113 116 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_3_1) (fun _ => v0_11_2_1) (fun _ => v0_11_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_11_4_0 : Floor4 α 0 11 4 0 174 :=
  floor4_step 0 11 4 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_4_0) (fun _ => v0_11_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_12_0_3 : Floor4 α 0 12 0 3 174 :=
  floor4_step 0 12 0 3 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_0_3) (fun _ => floor_zero _) (fun _ => v0_12_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_12_1_2 : Floor4 α 0 12 1 2 174 :=
  floor4_step 0 12 1 2 174 0 116 116 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_1_2) (fun _ => v0_12_0_2) (fun _ => v0_12_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_12_2_1 : Floor4 α 0 12 2 1 174 :=
  floor4_step 0 12 2 1 174 0 116 116 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_2_1) (fun _ => v0_12_1_1) (fun _ => v0_12_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_12_3_0 : Floor4 α 0 12 3 0 174 :=
  floor4_step 0 12 3 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_3_0) (fun _ => v0_12_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_11_0_2 : Floor4 α 1 11 0 2 151 :=
  floor4_step 1 11 0 2 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_0_2) (fun _ => floor_zero _) (fun _ => v1_11_0_1) (fun _ => v0_12_0_2) (by decide)
theorem v1_11_1_1 : Floor4 α 1 11 1 1 151 :=
  floor4_step 1 11 1 1 151 0 98 98 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_1_1) (fun _ => v1_11_0_1) (fun _ => v1_11_1_0) (fun _ => v0_12_1_1) (by decide)
theorem v1_11_2_0 : Floor4 α 1 11 2 0 151 :=
  floor4_step 1 11 2 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_2_0) (fun _ => v1_11_1_0) (fun _ => floor_zero _) (fun _ => v0_12_2_0) (by decide)
theorem v1_12_0_1 : Floor4 α 1 12 0 1 151 :=
  floor4_step 1 12 0 1 151 0 98 0 98 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_11_0_1) (fun _ => floor_zero _) (fun _ => v1_12_0_0) (fun _ => v0_13_0_1) (by decide)
theorem v1_12_1_0 : Floor4 α 1 12 1 0 151 :=
  floor4_step 1 12 1 0 151 0 98 98 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_11_1_0) (fun _ => v1_12_0_0) (fun _ => floor_zero _) (fun _ => v0_13_1_0) (by decide)
theorem v2_11_0_0 : Floor4 α 2 11 0 0 130 :=
  floor4_step 2 11 0 0 130 0 82 0 0 98 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_10_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_12_0_0) (by decide)
end SharpHyperbola.Mixed
