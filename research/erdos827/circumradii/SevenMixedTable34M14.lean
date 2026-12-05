import SevenMixedInitial27
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_14_0_0 : Floor4 α 0 14 0 0 116 :=
  floor4_step 0 14 0 0 116 0 74 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_13_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
