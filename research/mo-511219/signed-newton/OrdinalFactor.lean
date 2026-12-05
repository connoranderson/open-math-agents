import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Tactic

open CategoryTheory Simplicial
namespace AssocContraction

/-- Every monotone surjection of finite nonempty ordinals is a succession of
mergers of adjacent vertices. -/
theorem surjection_induction (m : ℕ)
    (P : ∀ n : ℕ, (Fin (n+1) →o Fin (m+1)) → Prop)
    (base : P m (OrderHom.id : Fin (m+1) →o Fin (m+1)))
    (step : ∀ (n : ℕ) (i : Fin (n+1)) (g : Fin (n+1) →o Fin (m+1)),
      Function.Surjective g → P n g → P (n+1) (g.comp i.predAboveOrderHom))
    (n : ℕ) (f : Fin (n+1) →o Fin (m+1)) (surj : Function.Surjective f) : P n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let θ : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom f
    by_cases inj : Function.Injective f
    · have same:=Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
      simp only [Fintype.card_fin] at same
      obtain rfl : n=m := by omega
      have : IsIso θ := SimplexCategory.isIso_of_bijective ⟨inj,surj⟩
      have eq : f=OrderHom.id := congrArg SimplexCategory.Hom.toOrderHom (SimplexCategory.eq_id_of_isIso θ)
      rw [eq]
      exact base
    · cases n with
      | zero => exact (inj (fun x y _=>Fin.ext (by have := x.isLt;have := y.isLt;omega))).elim
      | succ n =>
        obtain ⟨i,g,eq⟩:=SimplexCategory.eq_σ_comp_of_not_injective θ inj
        have rep : f=g.toOrderHom.comp i.predAboveOrderHom := congrArg SimplexCategory.Hom.toOrderHom eq
        have onto : Function.Surjective g.toOrderHom := by
          intro t
          obtain ⟨x,hx⟩:=surj t
          rw [rep] at hx
          exact ⟨i.predAbove x,hx⟩
        rw [rep]
        exact step n i g.toOrderHom onto (ih n (by omega) g.toOrderHom onto)

end AssocContraction
#print axioms AssocContraction.surjection_induction
