import ConicTwentyOne
import SignBoundary

/-! Nineteen standard-hyperbola points in general position contain a rainbow five. -/
open Finset Erdos827 EuclideanGeometry RectangularCircumradii
namespace ConicNineteen

def upperTen (i : Fin 7) : Fin 10 := ⟨i.val+3,by omega⟩
def lowerTen (i : Fin 7) : Fin 10 := ⟨6-i.val,by omega⟩

theorem ten_split (x : Fin 10 → ℝ) (hp : ∀ i, 0<x i) (ord : StrictMono x) (unequal : x 3*x 4*x 5*x 6≠1) :
    (∃ v : Fin 7 → Fin 10, Function.Injective v ∧ StrictMono (x ∘ v) ∧ HighQuad (x ∘ v)) ∨
    (∃ v : Fin 7 → Fin 10, Function.Injective v ∧ StrictMono (fun i => (x (v i))⁻¹) ∧
      HighQuad (fun i => (x (v i))⁻¹)) := by
  have up : StrictMono upperTen := fun i j h => by
    change i.val + 3 < j.val + 3
    omega
  have rev : StrictAnti lowerTen := fun i j h => by
    change 6-j.val<6-i.val
    omega
  by_cases high : 1<x 3*x 4*x 5*x 6
  · left
    exact ⟨upperTen,up.injective,ord.comp up,highQuad_of_minimum _ (fun i => hp _) (ord.comp up) high⟩
  · right
    let y (i : Fin 7) := (x (lowerTen i))⁻¹
    have inc : StrictMono y := fun i j h =>
      (inv_lt_inv₀ (hp _) (hp _)).mpr (ord (rev h))
    refine ⟨lowerTen,rev.injective,inc,highQuad_of_minimum y (fun i => inv_pos.mpr (hp _)) inc ?_⟩
    change 1 < (x 6)⁻¹*(x 5)⁻¹*(x 4)⁻¹*(x 3)⁻¹
    rw [← mul_inv_rev,← mul_inv_rev,← mul_inv_rev]
    apply (one_lt_inv₀ (mul_pos (hp 3) (mul_pos (hp 4) (mul_pos (hp 5) (hp 6))))).mpr
    convert lt_of_le_of_ne (le_of_not_gt high) unequal using 1
    ring

theorem five_of_ten (x : Fin 10 → ℝ) (hp : ∀ i, 0<x i) (ord : StrictMono x) (unequal : x 3*x 4*x 5*x 6≠1) :
    ∃ f : Fin 5 → Fin 10, Function.Injective f ∧ FiveGood (x ∘ f) := by
  rcases ten_split x hp ord unequal with ⟨v,vi,inc,qh⟩|⟨v,vi,inc,qh⟩
  · obtain ⟨j,ji,good⟩ := High.seven_good (x ∘ v) (fun i => hp _) qh inc
    exact ⟨v ∘ j,vi.comp ji.injective,good⟩
  · obtain ⟨j,ji,good⟩ := High.seven_good (fun i => (x (v i))⁻¹)
      (fun i => inv_pos.mpr (hp _)) qh inc
    refine ⟨v ∘ j,vi.comp ji.injective,?_⟩
    simpa only [FiveGood,Function.comp_apply,F_inv] using good

theorem nineteen_on_hyperbola (T : Finset ℝ) (nz : ∀ t∈T,t≠0) (size : 19≤T.card)
    (gp : NoFourConcyclic (T.image point : Set Plane)) :
    ∃Y⊆T.image point,Y.card=5 ∧ HasDistinctCircumradii Y := by
  classical
  by_cases eleven : 11≤(ConicSigns.squares T).card
  · exact from_distinct_squares T nz eleven
  let S := ConicSigns.squares T
  have cap := ConicSigns.card_squares T
  have card : S.card=10 := by change (ConicSigns.squares T).card=10;omega
  let x := S.orderEmbOfFin card
  have pre (i : Fin 10) : ∃ t∈T,t^2=x i := mem_image.mp (S.orderEmbOfFin_mem card i)
  choose t ht hx using pre
  have ti : Function.Injective t := fun i j eq => x.injective
    ((hx i).symm.trans ((congrArg (fun z : ℝ => z^2) eq).trans (hx j)))
  have hp (i : Fin 10) : 0<x i := hx i ▸ sq_pos_of_ne_zero (nz _ (ht i))
  have xm (i : Fin 10) : x i∈ConicSigns.squares T := S.orderEmbOfFin_mem card i
  have ne {i j : Fin 10} (h : i ≠ j) : x i ≠ x j := x.injective.ne h
  have separate : x 3*x 4*x 5*x 6≠1 := ConicSigns.no_unit_boundary nz gp size (by omega)
    (xm 3) (xm 4) (xm 5) (xm 6) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide))
  obtain ⟨f,fi,good⟩ := five_of_ten x hp x.strictMono separate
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


end ConicNineteen
