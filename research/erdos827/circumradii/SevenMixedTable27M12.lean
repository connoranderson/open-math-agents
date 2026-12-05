import SevenMixedInitial25
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_12_0_0 : Floor4 α 0 12 0 0 45 :=
  floor4_step 0 12 0 0 45 0 26 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_11_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
