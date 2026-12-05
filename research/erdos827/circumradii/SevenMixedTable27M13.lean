import SevenMixedTable27M12
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_12_0_1 : Floor4 α 0 12 0 1 74 :=
  floor4_step 0 12 0 1 74 0 45 0 45 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_0_1) (fun _ => floor_zero _) (fun _ => v0_12_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_12_1_0 : Floor4 α 0 12 1 0 74 :=
  floor4_step 0 12 1 0 74 0 45 45 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_1_0) (fun _ => v0_12_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_13_0_0 : Floor4 α 0 13 0 0 74 :=
  floor4_step 0 13 0 0 74 0 45 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_12_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
