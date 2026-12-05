import SevenMixedTable13M7
/-! Definitions for the seven-parameter comparison. -/

namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_8 : Floor4 α 0 0 0 8 3 :=
  floor4_step 0 0 0 8 3 0 0 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_7 : Floor4 α 0 0 1 7 1 :=
  floor4_base 0 0 1 7 (Or.inl rfl)
theorem v0_0_2_6 : Floor4 α 0 0 2 6 1 :=
  floor4_base 0 0 2 6 (Or.inl rfl)
theorem v0_0_3_5 : Floor4 α 0 0 3 5 1 :=
  floor4_base 0 0 3 5 (Or.inl rfl)
theorem v0_0_4_4 : Floor4 α 0 0 4 4 1 :=
  floor4_base 0 0 4 4 (Or.inl rfl)
theorem v0_0_5_3 : Floor4 α 0 0 5 3 1 :=
  floor4_base 0 0 5 3 (Or.inl rfl)
theorem v0_0_6_2 : Floor4 α 0 0 6 2 1 :=
  floor4_base 0 0 6 2 (Or.inl rfl)
theorem v0_0_7_1 : Floor4 α 0 0 7 1 1 :=
  floor4_base 0 0 7 1 (Or.inl rfl)
theorem v0_0_8_0 : Floor4 α 0 0 8 0 3 :=
  floor4_step 0 0 8 0 3 0 0 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_7 : Floor4 α 0 1 0 7 3 :=
  floor4_step 0 1 0 7 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_7) (fun _ => floor_zero _) (fun _ => v0_1_0_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_6 : Floor4 α 0 1 1 6 1 :=
  floor4_base 0 1 1 6 (Or.inl rfl)
theorem v0_1_2_5 : Floor4 α 0 1 2 5 1 :=
  floor4_base 0 1 2 5 (Or.inl rfl)
theorem v0_1_3_4 : Floor4 α 0 1 3 4 1 :=
  floor4_base 0 1 3 4 (Or.inl rfl)
theorem v0_1_4_3 : Floor4 α 0 1 4 3 1 :=
  floor4_base 0 1 4 3 (Or.inl rfl)
theorem v0_1_5_2 : Floor4 α 0 1 5 2 1 :=
  floor4_base 0 1 5 2 (Or.inl rfl)
theorem v0_1_6_1 : Floor4 α 0 1 6 1 1 :=
  floor4_base 0 1 6 1 (Or.inl rfl)
theorem v0_1_7_0 : Floor4 α 0 1 7 0 3 :=
  floor4_step 0 1 7 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_0) (fun _ => v0_1_6_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_6 : Floor4 α 0 2 0 6 3 :=
  floor4_step 0 2 0 6 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_6) (fun _ => floor_zero _) (fun _ => v0_2_0_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_5 : Floor4 α 0 2 1 5 1 :=
  floor4_base 0 2 1 5 (Or.inl rfl)
theorem v0_2_2_4 : Floor4 α 0 2 2 4 1 :=
  floor4_base 0 2 2 4 (Or.inl rfl)
theorem v0_2_3_3 : Floor4 α 0 2 3 3 1 :=
  floor4_base 0 2 3 3 (Or.inl rfl)
theorem v0_2_4_2 : Floor4 α 0 2 4 2 1 :=
  floor4_base 0 2 4 2 (Or.inl rfl)
theorem v0_2_5_1 : Floor4 α 0 2 5 1 1 :=
  floor4_base 0 2 5 1 (Or.inl rfl)
theorem v0_2_6_0 : Floor4 α 0 2 6 0 3 :=
  floor4_step 0 2 6 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_0) (fun _ => v0_2_5_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_5 : Floor4 α 0 3 0 5 3 :=
  floor4_step 0 3 0 5 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_5) (fun _ => floor_zero _) (fun _ => v0_3_0_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_4 : Floor4 α 0 3 1 4 1 :=
  floor4_base 0 3 1 4 (Or.inl rfl)
theorem v0_3_2_3 : Floor4 α 0 3 2 3 1 :=
  floor4_base 0 3 2 3 (Or.inl rfl)
theorem v0_3_3_2 : Floor4 α 0 3 3 2 1 :=
  floor4_base 0 3 3 2 (Or.inl rfl)
theorem v0_3_4_1 : Floor4 α 0 3 4 1 1 :=
  floor4_base 0 3 4 1 (Or.inl rfl)
theorem v0_3_5_0 : Floor4 α 0 3 5 0 3 :=
  floor4_step 0 3 5 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_0) (fun _ => v0_3_4_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_4 : Floor4 α 0 4 0 4 3 :=
  floor4_step 0 4 0 4 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_4) (fun _ => floor_zero _) (fun _ => v0_4_0_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_3 : Floor4 α 0 4 1 3 2 :=
  floor4_step 0 4 1 3 2 0 0 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_4_0_3) (fun _ => v0_4_1_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_2 : Floor4 α 0 4 2 2 3 :=
  floor4_step 0 4 2 2 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_2) (fun _ => v0_4_1_2) (fun _ => v0_4_2_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_1 : Floor4 α 0 4 3 1 2 :=
  floor4_step 0 4 3 1 2 0 0 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_4_2_1) (fun _ => v0_4_3_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_0 : Floor4 α 0 4 4 0 3 :=
  floor4_step 0 4 4 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_0) (fun _ => v0_4_3_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_3 : Floor4 α 0 5 0 3 3 :=
  floor4_step 0 5 0 3 3 0 1 0 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_3) (fun _ => floor_zero _) (fun _ => v0_5_0_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_2 : Floor4 α 0 5 1 2 3 :=
  floor4_step 0 5 1 2 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_2) (fun _ => v0_5_0_2) (fun _ => v0_5_1_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_1 : Floor4 α 0 5 2 1 3 :=
  floor4_step 0 5 2 1 3 0 1 1 1 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_1) (fun _ => v0_5_1_1) (fun _ => v0_5_2_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_0 : Floor4 α 0 5 3 0 3 :=
  floor4_step 0 5 3 0 3 0 1 1 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_0) (fun _ => v0_5_2_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_6 : Floor4 α 1 0 0 6 1 :=
  floor4_base 1 0 0 6 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v1_0_6_0 : Floor4 α 1 0 6 0 1 :=
  floor4_base 1 0 6 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v1_1_0_5 : Floor4 α 1 1 0 5 1 :=
  floor4_base 1 1 0 5 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v1_1_5_0 : Floor4 α 1 1 5 0 1 :=
  floor4_base 1 1 5 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v1_2_0_4 : Floor4 α 1 2 0 4 1 :=
  floor4_base 1 2 0 4 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v1_2_2_2 : Floor4 α 1 2 2 2 1 :=
  floor4_base 1 2 2 2 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v1_2_4_0 : Floor4 α 1 2 4 0 1 :=
  floor4_base 1 2 4 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v1_3_0_3 : Floor4 α 1 3 0 3 1 :=
  floor4_base 1 3 0 3 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v1_3_1_2 : Floor4 α 1 3 1 2 1 :=
  floor4_base 1 3 1 2 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v1_3_2_1 : Floor4 α 1 3 2 1 1 :=
  floor4_base 1 3 2 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v1_3_3_0 : Floor4 α 1 3 3 0 1 :=
  floor4_base 1 3 3 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v1_4_0_2 : Floor4 α 1 4 0 2 1 :=
  floor4_base 1 4 0 2 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v1_4_1_1 : Floor4 α 1 4 1 1 1 :=
  floor4_base 1 4 1 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v1_4_2_0 : Floor4 α 1 4 2 0 1 :=
  floor4_base 1 4 2 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
end SharpHyperbola.Mixed
