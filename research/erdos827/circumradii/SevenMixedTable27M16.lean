import SevenMixedTable27M15
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_10_0_6 : Floor4 α 0 10 0 6 254 :=
  floor4_step 0 10 0 6 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_0_6) (fun _ => floor_zero _) (fun _ => v0_10_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_10_1_5 : Floor4 α 0 10 1 5 235 :=
  floor4_step 0 10 1 5 235 0 158 174 166 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_1_5) (fun _ => v0_10_0_5) (fun _ => v0_10_1_4) (fun _ => floor_zero _) (by decide)
theorem v0_10_2_4 : Floor4 α 0 10 2 4 239 :=
  floor4_step 0 10 2 4 239 0 161 166 170 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_2_4) (fun _ => v0_10_1_4) (fun _ => v0_10_2_3) (fun _ => floor_zero _) (by decide)
theorem v0_10_3_3 : Floor4 α 0 10 3 3 241 :=
  floor4_step 0 10 3 3 241 0 163 170 170 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_3_3) (fun _ => v0_10_2_3) (fun _ => v0_10_3_2) (fun _ => floor_zero _) (by decide)
theorem v0_10_4_2 : Floor4 α 0 10 4 2 239 :=
  floor4_step 0 10 4 2 239 0 161 170 166 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_4_2) (fun _ => v0_10_3_2) (fun _ => v0_10_4_1) (fun _ => floor_zero _) (by decide)
theorem v0_10_5_1 : Floor4 α 0 10 5 1 235 :=
  floor4_step 0 10 5 1 235 0 158 166 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_5_1) (fun _ => v0_10_4_1) (fun _ => v0_10_5_0) (fun _ => floor_zero _) (by decide)
theorem v0_10_6_0 : Floor4 α 0 10 6 0 254 :=
  floor4_step 0 10 6 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_9_6_0) (fun _ => v0_10_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_11_0_5 : Floor4 α 0 11 0 5 254 :=
  floor4_step 0 11 0 5 254 0 174 0 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_0_5) (fun _ => floor_zero _) (fun _ => v0_11_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_11_1_4 : Floor4 α 0 11 1 4 244 :=
  floor4_step 0 11 1 4 244 0 166 174 171 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_1_4) (fun _ => v0_11_0_4) (fun _ => v0_11_1_3) (fun _ => floor_zero _) (by decide)
theorem v0_11_2_3 : Floor4 α 0 11 2 3 249 :=
  floor4_step 0 11 2 3 249 0 170 171 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_2_3) (fun _ => v0_11_1_3) (fun _ => v0_11_2_2) (fun _ => floor_zero _) (by decide)
theorem v0_11_3_2 : Floor4 α 0 11 3 2 249 :=
  floor4_step 0 11 3 2 249 0 170 174 171 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_3_2) (fun _ => v0_11_2_2) (fun _ => v0_11_3_1) (fun _ => floor_zero _) (by decide)
theorem v0_11_4_1 : Floor4 α 0 11 4 1 244 :=
  floor4_step 0 11 4 1 244 0 166 171 174 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_4_1) (fun _ => v0_11_3_1) (fun _ => v0_11_4_0) (fun _ => floor_zero _) (by decide)
theorem v0_11_5_0 : Floor4 α 0 11 5 0 254 :=
  floor4_step 0 11 5 0 254 0 174 174 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_10_5_0) (fun _ => v0_11_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_10_0_4 : Floor4 α 1 10 0 4 224 :=
  floor4_step 1 10 0 4 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_0_4) (fun _ => floor_zero _) (fun _ => v1_10_0_3) (fun _ => v0_11_0_4) (by decide)
theorem v1_10_1_3 : Floor4 α 1 10 1 3 222 :=
  floor4_step 1 10 1 3 222 0 149 151 151 171 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_1_3) (fun _ => v1_10_0_3) (fun _ => v1_10_1_2) (fun _ => v0_11_1_3) (by decide)
theorem v1_10_2_2 : Floor4 α 1 10 2 2 224 :=
  floor4_step 1 10 2 2 224 0 151 151 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_2_2) (fun _ => v1_10_1_2) (fun _ => v1_10_2_1) (fun _ => v0_11_2_2) (by decide)
theorem v1_10_3_1 : Floor4 α 1 10 3 1 222 :=
  floor4_step 1 10 3 1 222 0 149 151 151 171 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_3_1) (fun _ => v1_10_2_1) (fun _ => v1_10_3_0) (fun _ => v0_11_3_1) (by decide)
theorem v1_10_4_0 : Floor4 α 1 10 4 0 224 :=
  floor4_step 1 10 4 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_9_4_0) (fun _ => v1_10_3_0) (fun _ => floor_zero _) (fun _ => v0_11_4_0) (by decide)
theorem v1_11_0_3 : Floor4 α 1 11 0 3 224 :=
  floor4_step 1 11 0 3 224 0 151 0 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_0_3) (fun _ => floor_zero _) (fun _ => v1_11_0_2) (fun _ => v0_12_0_3) (by decide)
theorem v1_11_1_2 : Floor4 α 1 11 1 2 224 :=
  floor4_step 1 11 1 2 224 0 151 151 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_1_2) (fun _ => v1_11_0_2) (fun _ => v1_11_1_1) (fun _ => v0_12_1_2) (by decide)
theorem v1_11_2_1 : Floor4 α 1 11 2 1 224 :=
  floor4_step 1 11 2 1 224 0 151 151 151 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_2_1) (fun _ => v1_11_1_1) (fun _ => v1_11_2_0) (fun _ => v0_12_2_1) (by decide)
theorem v1_11_3_0 : Floor4 α 1 11 3 0 224 :=
  floor4_step 1 11 3 0 224 0 151 151 0 174 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_10_3_0) (fun _ => v1_11_2_0) (fun _ => floor_zero _) (fun _ => v0_12_3_0) (by decide)
theorem v2_10_0_2 : Floor4 α 2 10 0 2 197 :=
  floor4_step 2 10 0 2 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_9_0_2) (fun _ => floor_zero _) (fun _ => v2_10_0_1) (fun _ => v1_11_0_2) (by decide)
theorem v2_10_1_1 : Floor4 α 2 10 1 1 197 :=
  floor4_step 2 10 1 1 197 0 130 130 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_9_1_1) (fun _ => v2_10_0_1) (fun _ => v2_10_1_0) (fun _ => v1_11_1_1) (by decide)
theorem v2_10_2_0 : Floor4 α 2 10 2 0 197 :=
  floor4_step 2 10 2 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_9_2_0) (fun _ => v2_10_1_0) (fun _ => floor_zero _) (fun _ => v1_11_2_0) (by decide)
theorem v2_11_0_1 : Floor4 α 2 11 0 1 197 :=
  floor4_step 2 11 0 1 197 0 130 0 130 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_10_0_1) (fun _ => floor_zero _) (fun _ => v2_11_0_0) (fun _ => v1_12_0_1) (by decide)
theorem v2_11_1_0 : Floor4 α 2 11 1 0 197 :=
  floor4_step 2 11 1 0 197 0 130 130 0 151 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_10_1_0) (fun _ => v2_11_0_0) (fun _ => floor_zero _) (fun _ => v1_12_1_0) (by decide)
theorem v3_10_0_0 : Floor4 α 3 10 0 0 170 :=
  floor4_step 3 10 0 0 170 0 108 0 0 130 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_9_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_11_0_0) (by decide)
end SharpHyperbola.Mixed
