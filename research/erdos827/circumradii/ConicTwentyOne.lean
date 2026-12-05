import QuadOrder
import HighSeven
import ConicTwentyFive

/-! Twenty-one points on a rectangular hyperbola suffice without a general-position assumption. -/
open Finset Erdos827
namespace RectangularCircumradii

theorem five_of_eleven (x : Fin 11 → ℝ) (hp : ∀ i, 0<x i) (ord : StrictMono x) :
    ∃ f : Fin 5 → Fin 11, Function.Injective f ∧ FiveGood (x ∘ f) := by
  rcases eleven_split x hp ord with ⟨v,vi,inc,qh⟩|⟨v,vi,inc,qh⟩
  · obtain ⟨j,ji,good⟩ := High.seven_good (x ∘ v) (fun i => hp _) qh inc
    exact ⟨v ∘ j,vi.comp ji.injective,good⟩
  · obtain ⟨j,ji,good⟩ := High.seven_good (fun i => (x (v i))⁻¹)
      (fun i => inv_pos.mpr (hp _)) qh inc
    refine ⟨v ∘ j,vi.comp ji.injective,?_⟩
    simpa only [FiveGood,Function.comp_apply,F_inv] using good

theorem from_distinct_squares (T : Finset ℝ) (nz : ∀ t∈T, t≠0)
    (large : 11≤(T.image (fun x => x^2)).card) :
    ∃ Y ⊆ T.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
  let x := S.orderEmbOfFin card
  have pre (i : Fin 11) : ∃ t∈T,t^2=x i := mem_image.mp (sub (S.orderEmbOfFin_mem card i))
  choose t ht hx using pre
  have ti : Function.Injective t := fun i j eq => x.injective
    ((hx i).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (hx j)))
  have hp (i : Fin 11) : 0<x i := hx i ▸ sq_pos_of_ne_zero (nz _ (ht i))
  obtain ⟨f,fi,good⟩ := five_of_eleven x hp x.strictMono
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

theorem twenty_one_on_hyperbola (T : Finset ℝ) (nz : ∀ t∈T, t≠0) (size : 21≤T.card) :
    ∃ Y ⊆ T.image point, Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  apply from_distinct_squares T nz
  have he := T.card_filter_add_card_filter_not (fun t => 0≤t)
  let P := T.filter (fun t => 0≤t)
  let N := T.filter (fun t => ¬0≤t)
  have sqP : Set.InjOn (fun t : ℝ => t^2) (P : Set ℝ) := by
    intro a ha b hb eq
    simpa [abs_of_nonneg (mem_filter.mp ha).2,abs_of_nonneg (mem_filter.mp hb).2] using
      (sq_eq_sq_iff_abs_eq_abs a b).mp eq
  have sqN : Set.InjOn (fun t : ℝ => t^2) (N : Set ℝ) := by
    intro a ha b hb eq
    simpa [abs_of_neg (lt_of_not_ge (mem_filter.mp ha).2),abs_of_neg (lt_of_not_ge (mem_filter.mp hb).2)] using
      (sq_eq_sq_iff_abs_eq_abs a b).mp eq
  have hp : (P.image (fun t => t^2)).card ≤ (T.image (fun t => t^2)).card :=
    card_le_card (image_subset_image (filter_subset _ _))
  have hn : (N.image (fun t => t^2)).card ≤ (T.image (fun t => t^2)).card :=
    card_le_card (image_subset_image (filter_subset _ _))
  rw [card_image_of_injOn sqP] at hp
  rw [card_image_of_injOn sqN] at hn
  change P.card+N.card=T.card at he
  omega

end RectangularCircumradii
