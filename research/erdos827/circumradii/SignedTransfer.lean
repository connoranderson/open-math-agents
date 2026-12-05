import SignedOrder
import ConicTwentyOne
import SignBoundary

/-! A theorem on k squared parameters with no four-term product one implies
the general-position hyperbola theorem on 2k−1 signed parameters. -/
open Finset Erdos827 EuclideanGeometry
namespace RectangularCircumradii.Signed

def MagnitudeBound (k : ℕ) : Prop := ∀ (x : Fin k → ℝ), (∀ i,0<x i) → StrictMono x →
  Nonunit x → ∃ f : Fin 5 → Fin k, Function.Injective f ∧ FiveGood (x ∘ f)

theorem hyperbola_of_magnitudes {k : ℕ} (hyp : MagnitudeBound k)
    (T : Finset ℝ) (nz : ∀ t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    (size : 2*k-1≤T.card) : ∃Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  have split : ∃ A⊆T, k≤A.card ∧ ((∀ t∈A,0≤t) ∨ (∀ t∈A,t<0)) := by
    have sum := T.card_filter_add_card_filter_not (fun t => 0≤t)
    by_cases many : k≤(T.filter (fun t => 0≤t)).card
    · exact ⟨_,filter_subset _ _,many,Or.inl (fun _ ht => (mem_filter.mp ht).2)⟩
    · exact ⟨T.filter (fun t => ¬0≤t),filter_subset _ _,by omega,
        Or.inr (fun _ ht => lt_of_not_ge (mem_filter.mp ht).2)⟩
  obtain ⟨A,sub,large,side⟩ := split
  obtain ⟨S,sa,sc⟩ := exists_subset_card_eq large
  have inj : Set.InjOn (fun z : ℝ => z^2) (S : Set ℝ) := by
    intro a ha b hb eq
    have same := (sq_eq_sq_iff_abs_eq_abs a b).mp eq
    rcases side with pos|neg
    · simpa [abs_of_nonneg (pos a (sa ha)),abs_of_nonneg (pos b (sa hb))] using same
    · simpa [abs_of_neg (neg a (sa ha)),abs_of_neg (neg b (sa hb))] using same
  let W := S.image (fun z => z^2)
  have wc : W.card=k := (card_image_of_injOn inj).trans sc
  let x := W.orderEmbOfFin wc
  have pre (i : Fin k) : ∃t∈S,t^2=x i := mem_image.mp (W.orderEmbOfFin_mem wc i)
  choose t hS hx using pre
  have ht (i : Fin k) := sub (sa (hS i))
  have hp (i : Fin k) : 0<x i := hx i ▸ sq_pos_of_ne_zero (nz _ (ht i))
  have diff {a b : Fin k} (ab : a≠b) : (t a)^2≠(t b)^2 := by
    rw [hx,hx]
    exact x.injective.ne ab
  have nu : Nonunit x := by
    intro a b c d ab ac ad bc bd cd eq
    have prod : 0 ≤ (t a*t b)*(t c*t d) := by
      rcases side with pos|neg
      · exact mul_nonneg (mul_nonneg (pos _ (sa (hS _))) (pos _ (sa (hS _))))
          (mul_nonneg (pos _ (sa (hS _))) (pos _ (sa (hS _))))
      · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg _ (sa (hS _))).le (neg _ (sa (hS _))).le)
          (mul_nonneg_of_nonpos_of_nonpos (neg _ (sa (hS _))).le (neg _ (sa (hS _))).le)
    have sq : (t a*t b*t c*t d)^2=(1:ℝ)^2 := by simpa only [mul_pow,hx,one_pow] using eq
    have pos : 0≤t a*t b*t c*t d := by simpa only [mul_assoc] using prod
    have one : t a*t b*t c*t d=1 := by
      simpa only [abs_of_nonneg pos,abs_one] using (sq_eq_sq_iff_abs_eq_abs _ _).mp sq
    exact ConicSigns.exclude_one nz gp (ht a) (ht b) (ht c) (ht d)
      (diff ab) (diff ac) (diff ad) (diff bc) (diff bd) (diff cd) one
  obtain ⟨f,fi,good⟩ := hyp x hp x.strictMono nu
  have ti : Function.Injective t := fun a b eq => x.injective
    ((hx a).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (hx b)))
  let u := t ∘ f
  have ui : Function.Injective u := ti.comp fi
  have hu (i : Fin 5) := ht (f i)
  have form : (fun i : Fin 5 => (u i)^2)=x ∘ f := funext (fun i => hx (f i))
  refine ⟨univ.image (fun i => point (u i)), ?_, ?_,
    squared_parameters_good u (fun i => nz _ (hu i)) ui (form ▸ good)⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (hu i)
  · rw [card_image_of_injective]
    · simp
    · exact fun i j eq => ui (congrArg (fun p : Plane => p 0) eq)

end RectangularCircumradii.Signed
