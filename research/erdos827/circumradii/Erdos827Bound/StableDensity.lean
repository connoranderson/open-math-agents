import Erdos827Bound.StableBudget
import Erdos827Bound.ElevenDouble

/-! Average the 59-point lower bound over all 59-point subsets. -/
open Finset EuclideanGeometry Erdos827 ErdosFiftyNine RectangularCircumradii
namespace ConicGrowth

/-- A lower bound at 59 points gives a uniform density
of rainbow five-sets on every larger configuration. -/
theorem density_from_59 {L : ℕ}
    (lower : ∀{Y : Finset Plane},Y.card=59 → InGeneralPosition (Y:Set Plane) → L ≤ (distinctFives Y).card)
    {X : Finset Plane} (size : 59≤X.card)
    (gp : InGeneralPosition (X:Set Plane)) :
    L*X.card.choose 5 ≤ (distinctFives X).card*(59 : ℕ).choose 5 := by
  classical
  have inc : (X.powersetCard 59).card * L ≤
      (distinctFives X).card * (X.card-5).choose (59-5) := by
    apply card_mul_le_card_mul (fun (S Y : Finset Plane) => Y⊆S)
    · intro S hS
      obtain ⟨sub,h59⟩ := mem_powersetCard.mp hS
      have hs : (S:Set Plane) ⊆ (X:Set Plane) := coe_subset.mpr sub
      have gs : InGeneralPosition (S:Set Plane) :=
        ⟨Set.Triplewise.mono hs gp.1,fun T ht h4 => gp.2 T (ht.trans hs) h4⟩
      refine (lower h59 gs).trans (card_le_card ?_)
      intro Y hY
      obtain ⟨hy,good⟩ := mem_filter.mp hY
      obtain ⟨ys,h5⟩ := mem_powersetCard.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ys.trans sub,h5⟩,good⟩,ys⟩
    · intro Y hY
      obtain ⟨sub,h5⟩ := mem_powersetCard.mp (mem_filter.mp hY).1
      change ((X.powersetCard 59).filter (Y⊆·)).card≤_
      rw [card_filter_powersetCard_subset Y X 59 sub (by omega),h5]
  rw [card_powersetCard] at inc
  let r := (X.card-5).choose (59-5)
  have hr : 0<r := Nat.choose_pos (by omega)
  have z := Nat.mul_le_mul_right ((59:ℕ).choose 5) inc
  have c := Nat.choose_mul (n:=X.card) (show 5≤59 by decide)
  apply le_of_mul_le_mul_right (a:=r) _ hr
  calc
    (L*X.card.choose 5)*r = L*(X.card.choose 59*(59:ℕ).choose 5) := by rw [c];ring
    _ = _ := by ring
    _ ≤ _ := z
    _ = ((distinctFives X).card*(59:ℕ).choose 5)*r := by ring


theorem at_sixty {L M : ℕ}
    (lower : ∀{Y : Finset Plane},Y.card=59 → InGeneralPosition (Y:Set Plane) → L ≤ (distinctFives Y).card)
    (round : ∀k : ℕ,60*L ≤ 55*k → M ≤ k)
    {X : Finset Plane} (sz : X.card=60) (gp : InGeneralPosition (X:Set Plane)) :
    M ≤ (distinctFives X).card := by
  have h := density_from_59 (X:=X) (L:=L) (fun sz => lower sz) (by omega) gp
  rw [sz] at h
  norm_num [Nat.choose] at h
  apply round
  omega

theorem one_hundred_ninety_two_at_60 {X : Finset Plane} (sz : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 192 ≤ (distinctFives X).card :=
  at_sixty (L:=176) (fun sz => one_hundred_seventy_six_at_59 sz) (by omega) sz gp

theorem three_hundred_thirty_two_at_60 (nine : Selection 9) {X : Finset Plane} (sz : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 332 ≤ (distinctFives X).card :=
  at_sixty (L:=304) (fun sz => FanStability.three_hundred_four_at_59 nine sz) (by omega) sz gp

end ConicGrowth
