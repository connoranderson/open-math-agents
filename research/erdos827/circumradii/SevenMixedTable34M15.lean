import SevenMixedTable34M14
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_13_0_2 : Floor4 α 0 13 0 2 174 :=
  floor4_step 0 13 0 2 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_0_2) (fun _ => floor_zero _) (fun _ => v0_13_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_13_1_1 : Floor4 α 0 13 1 1 174 :=
  floor4_step 0 13 1 1 174 0 116 116 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_1_1) (fun _ => v0_13_0_1) (fun _ => v0_13_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_13_2_0 : Floor4 α 0 13 2 0 174 :=
  floor4_step 0 13 2 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_2_0) (fun _ => v0_13_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_14_0_1 : Floor4 α 0 14 0 1 174 :=
  floor4_step 0 14 0 1 174 0 116 0 116 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_13_0_1) (fun _ => floor_zero _) (fun _ => v0_14_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_14_1_0 : Floor4 α 0 14 1 0 174 :=
  floor4_step 0 14 1 0 174 0 116 116 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_13_1_0) (fun _ => v0_14_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_15_0_0 : Floor4 α 0 15 0 0 174 :=
  floor4_step 0 15 0 0 174 0 116 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_14_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_13_0_0 : Floor4 α 1 13 0 0 151 :=
  floor4_step 1 13 0 0 151 0 98 0 0 116 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_12_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_14_0_0) (by decide)
end SharpHyperbola.Mixed
