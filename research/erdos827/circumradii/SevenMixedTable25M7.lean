import SevenMixedInitial13
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_6_0_1 : Floor4 α 0 6 0 1 1 :=
  floor4_base 0 6 0 1 (Or.inr ⟨rfl,Or.inl rfl⟩)
theorem v0_6_1_0 : Floor4 α 0 6 1 0 1 :=
  floor4_base 0 6 1 0 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
theorem v0_7_0_0 : Floor4 α 0 7 0 0 1 :=
  floor4_base 0 7 0 0 (Or.inr ⟨rfl,Or.inl rfl⟩)
end SharpHyperbola.Mixed
