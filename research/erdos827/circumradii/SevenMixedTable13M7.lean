import SevenMixedFour
/-! Definitions for the seven-parameter comparison. -/

namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_7 : Floor4 α 0 0 0 7 1 :=
  floor4_base 0 0 0 7 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_0_7_0 : Floor4 α 0 0 7 0 1 :=
  floor4_base 0 0 7 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v0_1_0_6 : Floor4 α 0 1 0 6 1 :=
  floor4_base 0 1 0 6 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_1_6_0 : Floor4 α 0 1 6 0 1 :=
  floor4_base 0 1 6 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v0_2_0_5 : Floor4 α 0 2 0 5 1 :=
  floor4_base 0 2 0 5 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_2_5_0 : Floor4 α 0 2 5 0 1 :=
  floor4_base 0 2 5 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v0_3_0_4 : Floor4 α 0 3 0 4 1 :=
  floor4_base 0 3 0 4 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_3_2_2 : Floor4 α 0 3 2 2 1 :=
  floor4_base 0 3 2 2 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v0_3_4_0 : Floor4 α 0 3 4 0 1 :=
  floor4_base 0 3 4 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v0_4_0_3 : Floor4 α 0 4 0 3 1 :=
  floor4_base 0 4 0 3 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_4_1_2 : Floor4 α 0 4 1 2 1 :=
  floor4_base 0 4 1 2 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v0_4_2_1 : Floor4 α 0 4 2 1 1 :=
  floor4_base 0 4 2 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v0_4_3_0 : Floor4 α 0 4 3 0 1 :=
  floor4_base 0 4 3 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v0_5_0_2 : Floor4 α 0 5 0 2 1 :=
  floor4_base 0 5 0 2 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_5_1_1 : Floor4 α 0 5 1 1 1 :=
  floor4_base 0 5 1 1 (Or.inr ⟨rfl,Or.inr (Or.inr ⟨by decide,by decide⟩)⟩)
theorem v0_5_2_0 : Floor4 α 0 5 2 0 1 :=
  floor4_base 0 5 2 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
end SharpHyperbola.Mixed
