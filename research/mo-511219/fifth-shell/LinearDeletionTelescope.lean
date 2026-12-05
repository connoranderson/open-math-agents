import LinearSeriesMass

/-! Multiplying the estimates for one removed site bounds any nested quotient. -/
open Finset
namespace LinearShell

theorem deletion_telescope {α : Type*} [DecidableEq α] (P : Finset α→Seriesˣ)
    {r δ F : ℝ} (hr : 0≤r) (hδ : δ<1) (hF : 0≤F) (hL : 1/(1-δ)≤F) (M : ℕ)
    {B U : Finset α} (sub : B⊆U)
    (step : ∀A⊆U,∀x∈A, mass r M (↑(P A*(P (A.erase x))⁻¹)-1)≤δ) :
    mass r M (↑(P B*(P U)⁻¹))≤F^(U\B).card := by
  classical
  have aux (S : Finset α) (su : S⊆U) (bs : B⊆S) :
      mass r M (↑(P B*(P S)⁻¹))≤F^(S\B).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases eq : S=B
      · subst S;simp
      · have nonempty : (S\B).Nonempty:=sdiff_nonempty.mpr (fun h=>eq (Subset.antisymm h bs))
        obtain ⟨x,hx⟩:=nonempty
        obtain ⟨xs,xb⟩:=mem_sdiff.mp hx
        let V:=S.erase x
        have bv : B⊆V:=by
          intro b hb
          exact mem_erase.mpr ⟨fun e=>xb (e ▸ hb),bs hb⟩
        have down:=ih V (erase_ssubset xs) ((erase_subset ..).trans su) bv
        let Q:=P S*(P V)⁻¹
        have up := (mass_inverse_bound hr hδ M Q (step S su x xs)).trans hL
        have rem : V\B=(S\B).erase x := by
          ext y
          simp [V,and_assoc]
        have card : (V\B).card+1=(S\B).card := by rw [rem,card_erase_add_one hx]
        have eqp : (↑(P B*(P S)⁻¹):Series) = ↑(P B*(P V)⁻¹) * (↑(Q⁻¹):Series) := by
          rw [←Units.val_mul]
          congr 1
          dsimp [Q]
          group
        rw [eqp,←card,pow_succ]
        apply (mass_mul_le hr M _ _).trans
        exact mul_le_mul down up (mass_nonneg hr M _) (pow_nonneg hF _)
  exact aux U Subset.rfl sub

end LinearShell
#print axioms LinearShell.deletion_telescope
