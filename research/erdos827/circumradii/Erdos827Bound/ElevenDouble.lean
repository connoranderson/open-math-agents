import Erdos827Bound.ConicGrowth
import ConicNineteen
/-! On eleven distinct magnitudes, at least two different five-sets are rainbow. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
namespace ConicGrowth

private def pivot (d : Fin 11) : Fin 11 := ⟨max 3 (min 7 d.val),by omega⟩
private def middle (x : Fin 11 → ℝ) (d : Fin 11) :=
  x (d.succAbove 3)*x (d.succAbove 4)*x (d.succAbove 5)*x (d.succAbove 6)

private theorem product_pivot (x : Fin 11 → ℝ) (d : Fin 11) :
    middle x d*x (pivot d)=x 3*x 4*x 5*x 6*x 7 := by
  fin_cases d
  · change x 4*x 5*x 6*x 7*x 3=_;ring
  · change x 4*x 5*x 6*x 7*x 3=_;ring
  · change x 4*x 5*x 6*x 7*x 3=_;ring
  · change x 4*x 5*x 6*x 7*x 3=_;ring
  · change x 3*x 5*x 6*x 7*x 4=_;ring
  · change x 3*x 4*x 6*x 7*x 5=_;ring
  · change x 3*x 4*x 5*x 7*x 6=_;ring
  · change x 3*x 4*x 5*x 6*x 7=_;ring
  · change x 3*x 4*x 5*x 6*x 7=_;ring
  · change x 3*x 4*x 5*x 6*x 7=_;ring
  · change x 3*x 4*x 5*x 6*x 7=_;ring

private theorem pivot_card : ∀ k : Fin 11,(univ.filter (fun d : Fin 11 => pivot d=k)).card ≤ 4 := by
  decide +kernel

private theorem choose_deletion {x : Fin 11 → ℝ} (inc : StrictMono x)
    {I : Finset (Fin 11)} (five : I.card=5) : ∃d∈I,middle x d≠1 := by
  classical
  by_contra! bad
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<I.card)
  have sub : I ⊆ univ.filter (fun d : Fin 11 => pivot d=pivot i) := by
    intro d hd
    refine mem_filter.mpr ⟨mem_univ d,?_⟩
    apply inc.injective
    have h := (product_pivot x d).trans (product_pivot x i).symm
    simpa only [bad d hd,bad i hi,one_mul] using h
  have b := (card_le_card sub).trans (pivot_card (pivot i))
  omega

theorem two_on_eleven : Floor 11 2 := by
  classical
  intro S Y sub sz curve distinct
  obtain ⟨t,pt,nz,ord⟩ := enumerate sz curve distinct
  let x (i : Fin 11) := (t i)^2
  have hp (i : Fin 11) : 0 < x i := sq_pos_of_ne_zero (nz i)
  obtain ⟨f,fi,fg⟩ := five_of_eleven x hp ord
  let I := univ.image f
  have cardI : I.card=5 := by dsimp [I];rw [card_image_of_injective _ fi];simp
  obtain ⟨d,hd,valid⟩ := choose_deletion (x:=x) ord cardI
  obtain ⟨q,qi,qg⟩ := ConicNineteen.five_of_ten (x ∘ d.succAbove) (fun i => hp _)
    (ord.comp (Fin.strictMono_succAbove d)) valid
  let f' := d.succAbove ∘ q
  have fi' : Function.Injective f' := (Fin.strictMono_succAbove d).injective.comp qi
  have a := selected_mem sub pt nz ord fi fg
  have b := selected_mem sub pt nz ord fi' qg
  have hd1 : point (t d)∈selected t f := by
    obtain ⟨i,_,eq⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨i,mem_univ _,congrArg (fun i => point (t i)) eq⟩
  have hd2 : point (t d)∉selected t f' := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    have se := congrArg (fun p : Plane => (p 0)^2) eq
    exact Fin.succAbove_ne d (q j) (ord.injective se)
  have ne : selected t f≠selected t f' := fun e => hd2 (e ▸ hd1)
  have both := card_le_card (insert_subset a (singleton_subset_iff.mpr b))
  rwa [card_pair ne] at both

theorem one_hundred_seventy_six : ConicYield.QuadraticCount 176 :=
  quadratic_of_standard (standard_floor (P:=4) (Q:=7) two_on_eleven (by omega) (by omega))

theorem one_hundred_seventy_six_at_59 {X : Finset Plane} (size : X.card=59)
    (gp : InGeneralPosition (X:Set Plane)) : 176 ≤ (distinctFives X).card :=
  ConicYield.at_59 one_hundred_seventy_six (by decide) size gp

end ConicGrowth
