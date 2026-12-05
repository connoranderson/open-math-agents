import SevenMixedTable27M13
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_12_0_2 : Floor4 α 0 12 0 2 116 :=
  floor4_step 0 12 0 2 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_0_2) (fun _ => floor_zero _) (fun _ => v0_12_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_12_1_1 : Floor4 α 0 12 1 1 116 :=
  floor4_step 0 12 1 1 116 0 74 74 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_1_1) (fun _ => v0_12_0_1) (fun _ => v0_12_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_12_2_0 : Floor4 α 0 12 2 0 116 :=
  floor4_step 0 12 2 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_2_0) (fun _ => v0_12_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_13_0_1 : Floor4 α 0 13 0 1 116 :=
  floor4_step 0 13 0 1 116 0 74 0 74 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_0_1) (fun _ => floor_zero _) (fun _ => v0_13_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_13_1_0 : Floor4 α 0 13 1 0 116 :=
  floor4_step 0 13 1 0 116 0 74 74 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_1_0) (fun _ => v0_13_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_12_0_0 : Floor4 α 1 12 0 0 98 :=
  floor4_step 1 12 0 0 98 45 61 0 0 0 (by decide)
    (fun _ => v0_12_0_0) (fun _ => v1_11_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
