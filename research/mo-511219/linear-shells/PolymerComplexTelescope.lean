import PolymerMajorant
import Mathlib.Analysis.Complex.Basic

open Finset LinearShell
namespace PolygonPolymer

private theorem reciprocal_small {a b : ℂ} (h : ‖a/b-1‖≤delta) : ‖b/a‖≤factor := by
  have tri:=norm_sub_norm_le (1 : ℂ) (a/b)
  rw [norm_one,norm_sub_rev] at tri
  have lower : 1-delta≤‖a/b‖ := by linarith
  have pos : 0<‖a/b‖ := lt_of_lt_of_le (by norm_num) lower
  rw [←inv_div, norm_inv,inv_eq_one_div]
  apply (div_le_iff₀ pos).mpr
  have m:=mul_le_mul_of_nonneg_left lower (by norm_num : 0≤factor)
  norm_num [factor,delta] at m ⊢
  linarith

theorem complex_telescope {α : Type*} [DecidableEq α] (Z : Finset α→ℂ) (E : Finset α)
    (nz : ∀A⊆E,Z A≠0) (small : ∀A⊆E,∀x∈A,‖Z A/Z (A.erase x)-1‖≤delta)
    (B : Finset α) (be : B⊆E) : ‖Z B/Z E‖ ≤factor^(E\B).card := by
  classical
  have aux (S : Finset α) (se : S⊆E) (bs : B⊆S) : ‖Z B/Z S‖≤factor^(S\B).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases eq : S=B
      · subst B;simp [nz S se]
      · obtain ⟨x,hx⟩:=(sdiff_nonempty.mpr (fun rev=>eq (Subset.antisymm rev bs)))
        obtain ⟨xs,xb⟩:=mem_sdiff.mp hx
        let V:=S.erase x
        have vs : V⊆S := erase_subset ..
        have bv : B⊆V:=fun y yb=>mem_erase.mpr ⟨fun eq=>xb (eq ▸ yb),bs yb⟩
        have down:=ih V (erase_ssubset xs) (vs.trans se) bv
        have up : ‖Z V/Z S‖≤factor:=reciprocal_small (small S se x xs)
        have rem : V\B=(S\B).erase x := by ext;simp [V,and_assoc]
        have card : (V\B).card+1=(S\B).card := by rw [rem,card_erase_add_one hx]
        have eqv : Z B/Z S=Z B/Z V*(Z V/Z S) := by field_simp [nz V (vs.trans se)]
        rw [eqv,norm_mul,←card,pow_succ]
        exact mul_le_mul down up (norm_nonneg _) (by positivity)
  exact aux E Subset.rfl be

end PolygonPolymer
#print axioms PolygonPolymer.complex_telescope
