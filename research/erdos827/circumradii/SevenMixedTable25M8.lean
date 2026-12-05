import SevenMixedTable25M7
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_6_0_2 : Floor4 α 0 6 0 2 3 :=
  floor4_step 0 6 0 2 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_2) (fun _ => floor_zero _) (fun _ => v0_6_0_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_1 : Floor4 α 0 6 1 1 3 :=
  floor4_step 0 6 1 1 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_1) (fun _ => v0_6_0_1) (fun _ => v0_6_1_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_0 : Floor4 α 0 6 2 0 3 :=
  floor4_step 0 6 2 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_0) (fun _ => v0_6_1_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_7_0_1 : Floor4 α 0 7 0 1 3 :=
  floor4_step 0 7 0 1 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_0_1) (fun _ => floor_zero _) (fun _ => v0_7_0_0) (fun _ => floor_zero _) (by decide)
theorem v0_7_1_0 : Floor4 α 0 7 1 0 3 :=
  floor4_step 0 7 1 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_6_1_0) (fun _ => v0_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_8_0_0 : Floor4 α 0 8 0 0 3 :=
  floor4_step 0 8 0 0 3 0 1 0 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_7_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_1 : Floor4 α 1 5 0 1 1 :=
  floor4_base 1 5 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v1_5_1_0 : Floor4 α 1 5 1 0 1 :=
  floor4_base 1 5 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v1_6_0_0 : Floor4 α 1 6 0 0 1 :=
  floor4_base 1 6 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
