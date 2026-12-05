import GPEightResult
import GPEightSigns

/-! Distinct squared magnitudes in a general-position signed set yield a rainbow five. -/
open Finset Erdos827 EuclideanGeometry
namespace RectangularCircumradii.Signed.GPEight

theorem magnitude_eight_gp (x t : Fin 8 → ℝ) (hp : ∀i,0<x i) (ord : StrictMono x)
    (parity : ∀ a b c d, a<b → b<c → c<d → x a*x b*x c*x d=1 → t a*t b*t c*t d = -1) :
    ∃ f : Fin 5 → Fin 8, Function.Injective f ∧ FiveGood (x ∘ f) :=
  (eight_dichotomy x hp ord).resolve_right (not_exceptional x t parity)

theorem rainbow_of_eight_magnitudes {T : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (mag : 8 ≤ (ConicSigns.squares T).card) :
    ∃ Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  obtain ⟨W,sub,size⟩ := exists_subset_card_eq mag
  let x := W.orderEmbOfFin size
  have pre (i : Fin 8) : ∃t∈T,t^2=x i := mem_image.mp (sub (W.orderEmbOfFin_mem size i))
  choose t ht sq using pre
  have hp (i : Fin 8) : 0<x i := sq i ▸ sq_pos_of_ne_zero (nz _ (ht i))
  have diff {i j : Fin 8} (ne : i≠j) : (t i)^2≠(t j)^2 := by
    rw [sq,sq]
    exact x.injective.ne ne
  have parity (a b c d : Fin 8) (ab : a < b) (bc : b < c) (cd : c < d)
      (unit : x a*x b*x c*x d=1) : t a*t b*t c*t d = -1 := by
    have pow : (t a*t b*t c*t d)^2=(1:ℝ)^2 := by simpa only [mul_pow,sq,one_pow] using unit
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp pow with pos|neg
    · exact (ConicSigns.exclude_one nz gp (ht a) (ht b) (ht c) (ht d) (diff ab.ne)
        (diff (ab.trans bc).ne) (diff ((ab.trans bc).trans cd).ne) (diff bc.ne)
        (diff (bc.trans cd).ne) (diff cd.ne) pos).elim
    · exact neg
  obtain ⟨f,fi,good⟩ := magnitude_eight_gp x t hp x.strictMono parity
  have ti : Function.Injective t := fun a b eq => x.injective
    ((sq a).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (sq b)))
  let u := t ∘ f
  have ui : Function.Injective u := ti.comp fi
  have hu (i : Fin 5) := ht (f i)
  have form : (fun i : Fin 5 => (u i)^2)=x ∘ f := funext (fun i => sq (f i))
  refine ⟨univ.image (fun i => point (u i)), ?_, ?_,
    squared_parameters_good u (fun i => nz _ (hu i)) ui (form ▸ good)⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ (hu i)
  · rw [card_image_of_injective]
    · simp
    · exact fun i j eq => ui (congrArg (fun p : Plane => p 0) eq)

end RectangularCircumradii.Signed.GPEight
