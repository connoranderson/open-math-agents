import Erdos827Bound.ConicYield

/-! Average the 59-point lower bound over all 59-point subsets. -/
open Finset EuclideanGeometry Erdos827 ErdosFiftyNine RectangularCircumradii
namespace ConicYield

/-- Ninety-six rainbow five-sets on every 59 points give a uniform positive density
of rainbow five-sets on every larger configuration. -/
theorem rainbow_density {X : Finset Plane} (size : 59≤X.card)
    (gp : InGeneralPosition (X:Set Plane)) :
    96*X.card.choose 5 ≤ (distinctFives X).card*(59 : ℕ).choose 5 := by
  classical
  have inc : (X.powersetCard 59).card * 96 ≤
      (distinctFives X).card * (X.card-5).choose (59-5) := by
    apply card_mul_le_card_mul (fun (S Y : Finset Plane) => Y⊆S)
    · intro S hS
      obtain ⟨sub,h59⟩ := mem_powersetCard.mp hS
      have hs : (S:Set Plane) ⊆ (X:Set Plane) := coe_subset.mpr sub
      have gs : InGeneralPosition (S:Set Plane) :=
        ⟨Set.Triplewise.mono hs gp.1,fun T ht h4 => gp.2 T (ht.trans hs) h4⟩
      refine (ninetysix_at_59 h59 gs).trans (card_le_card ?_)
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
    (96*X.card.choose 5)*r = 96*(X.card.choose 59*(59:ℕ).choose 5) := by rw [c];ring
    _ = _ := by ring
    _ ≤ _ := z
    _ = ((distinctFives X).card*(59:ℕ).choose 5)*r := by ring

theorem one_hundred_five_at_60 {X : Finset Plane} (size : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 105≤(distinctFives X).card := by
  have h := rainbow_density (X:=X) (by omega) gp
  rw [size] at h
  norm_num [Nat.choose] at h
  omega

end ConicYield
