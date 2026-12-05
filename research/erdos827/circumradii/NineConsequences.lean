import NineResult
import Erdos827Bound.StableBudget
import ThresholdConic

/-! Nine distinct magnitudes, seventeen arbitrary points on the hyperbola,
and the resulting unconditional multiplicity in the plane. -/
open Finset EuclideanGeometry Erdos827 ErdosFiftyNine RectangularCircumradii
namespace NineCircumradii

theorem from_squares (T : Finset ℝ) (nz : ∀ t∈T, t≠0)
    (large : 9≤(T.image (fun x => x^2)).card) :
    ∃ Y ⊆ T.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
  let x := S.orderEmbOfFin card
  have pre (i : Fin 9) : ∃ t∈T,t^2=x i := mem_image.mp (sub (S.orderEmbOfFin_mem card i))
  choose t ht hx using pre
  have ti : Function.Injective t := fun i j eq => x.injective
    ((hx i).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (hx j)))
  have hp (i : Fin 9) : 0<x i := hx i ▸ sq_pos_of_ne_zero (nz _ (ht i))
  obtain ⟨f,fi,good⟩ := RectangularCircumradii.Signed.Nine.magnitude_nine x hp x.strictMono
  let u := t ∘ f
  have ui : Function.Injective u := ti.comp fi
  have hu (i : Fin 5) := ht (f i)
  have form : (fun i : Fin 5 => (u i)^2) = x ∘ f := funext (fun i => hx (f i))
  refine ⟨univ.image (fun i => point (u i)), ?_, ?_,
    squared_parameters_good u (fun i => nz _ (hu i)) ui (form ▸ good)⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (hu i)
  · rw [card_image_of_injective]
    · simp
    · exact fun i j eq => ui (congrArg (fun p : Plane => p 0) eq)


theorem seventeen_on_hyperbola : ThresholdConic.Bound 17 := by
  intro T nz large
  apply from_squares T nz
  have h := ConicSigns.card_squares T
  change T.card ≤ 2*(T.image (fun x => x^2)).card at h
  omega

theorem at_59 {X : Finset Plane} (size : X.card=59) (gp : InGeneralPosition (X:Set Plane)) :
    304≤(distinctFives X).card :=
  FanStability.three_hundred_four_at_59 RectangularCircumradii.Signed.Nine.magnitude_nine size gp

theorem rainbow_density {X : Finset Plane} (size : 59≤X.card)
    (gp : InGeneralPosition (X:Set Plane)) :
    304*X.card.choose 5 ≤ (distinctFives X).card*(59 : ℕ).choose 5 := by
  classical
  have inc : (X.powersetCard 59).card * 304 ≤
      (distinctFives X).card * (X.card-5).choose (59-5) := by
    apply card_mul_le_card_mul (fun (S Y : Finset Plane) => Y⊆S)
    · intro S hS
      obtain ⟨sub,h59⟩ := mem_powersetCard.mp hS
      have hs : (S:Set Plane) ⊆ (X:Set Plane) := coe_subset.mpr sub
      have gs : InGeneralPosition (S:Set Plane) :=
        ⟨Set.Triplewise.mono hs gp.1,fun T ht h4 => gp.2 T (ht.trans hs) h4⟩
      refine (at_59 h59 gs).trans (card_le_card ?_)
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
    (304*X.card.choose 5)*r = 304*(X.card.choose 59*(59:ℕ).choose 5) := by rw [c];ring
    _ = _ := by ring
    _ ≤ _ := z
    _ = ((distinctFives X).card*(59:ℕ).choose 5)*r := by ring

theorem at_60 {X : Finset Plane} (size : X.card=60)
    (gp : InGeneralPosition (X:Set Plane)) : 332≤(distinctFives X).card := by
  have h := rainbow_density (X:=X) (by omega) gp
  rw [size] at h
  norm_num [Nat.choose] at h
  omega


end NineCircumradii
