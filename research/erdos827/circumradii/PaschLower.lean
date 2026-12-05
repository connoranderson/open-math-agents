import PaschParameters
import PaschRepeat
import SixteenBridge
import Erdos827Bound.Geometry

/-! A six-label Pasch system yields a twelve-point general-position obstruction. -/
open Finset EuclideanGeometry Erdos827
namespace RectangularCircumradii.Pasch12

theorem bad (x : Fin 6 → ℝ) (pos : ∀ i,0<x i)
    (e1 : F (x 0) (x 1) (x 4)=F (x 0) (x 2) (x 5))
    (e2 : F (x 0) (x 1) (x 4)=F (x 1) (x 3) (x 5))
    (e3 : F (x 0) (x 1) (x 4)=F (x 2) (x 3) (x 4))
    (Y : Finset Plane) (sub : Y⊆points x) (size : Y.card=5) : ¬ HasDistinctCircumradii Y := by
  classical
  let eqv := Fintype.equivFinOfCardEq (show Fintype.card {y // y∈Y}=5 by simpa using size)
  let v (i : Fin 5) : Plane := (eqv.symm i).val
  have hv (i : Fin 5) : v i∈Y := (eqv.symm i).property
  have rep (i : Fin 5) : ∃ s : Fin 12, point (parameter x s) = v i := by
    obtain ⟨s,_,he⟩ := mem_image.mp (sub (hv i))
    exact ⟨s,he⟩
  choose ix repr using rep
  let t (i : Fin 5) := parameter x (ix i)
  have ti : Function.Injective t := by
    intro i j e
    apply eqv.symm.injective
    apply Subtype.ext
    exact (repr i).symm.trans ((congrArg point e).trans (repr j))
  have inY (i : Fin 5) : point (t i)∈Y := (repr i).symm ▸ hv i
  obtain ⟨i,j,ne,eq⟩ := repeat_triple x e1 e2 e3 (fun k => mag (ix k))
  apply CounterEight.bad_selection t (fun i => parameter_ne x pos _) ti inY ne
  have xs : (fun i => (t i)^2)=x ∘ (fun i => mag (ix i)) := funext fun i => parameter_sq x pos _
  rwa [xs]


theorem lower (x : Fin 6 → ℝ) (pos : ∀ i,0<x i) (inj : Function.Injective x)
    (no : ∀ a b c d : Fin 6, a≤b → b≤c → c≤d → a<c → b<d → x a*x b*x c*x d≠1)
    (e1 : F (x 0) (x 1) (x 4)=F (x 0) (x 2) (x 5))
    (e2 : F (x 0) (x 1) (x 4)=F (x 1) (x 3) (x 5))
    (e3 : F (x 0) (x 1) (x 4)=F (x 2) (x 3) (x 4)) : 13≤Erdos827.n 5 := by
  unfold Erdos827.n
  apply le_csInf
  · exact ⟨62,fun X hX hg => Erdos827Bound.exists_five_distinct_circumradii X hX hg.2⟩
  · intro m hm
    by_contra! h
    have small : m≤(points x).card := by rw [cardinal x pos inj]; omega
    obtain ⟨V,hv,cardV⟩ := le_card_iff_exists_subset_card.mp small
    have hg := general x pos no
    have gen : InGeneralPosition (V : Set Plane) := ⟨hg.1.mono hv,fun T ht => hg.2 T (ht.trans hv)⟩
    obtain ⟨Y,hY,hy,rainbow⟩ := hm V cardV gen
    exact bad x pos e1 e2 e3 Y (hY.trans hv) hy rainbow

end RectangularCircumradii.Pasch12
