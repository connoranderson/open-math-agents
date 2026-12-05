import ExtremeOrderGeometry
import ConvexChordLift

/-! Ordering an extreme five-set of the Euclidean plane by rays at a supporting vertex. -/

open Finset EuclideanGeometry Erdos827 RectangularCircumradii
noncomputable section
namespace ConvexFiveOrder

theorem ordered_vertices {n : ℕ} {X : Finset Plane} (card : X.card=n+1)
    (gp : InGeneralPosition (X:Set Plane))
    (extreme : ∀x∈X,x∉convexHull ℝ (↑(X.erase x):Set Plane)) :
    ∃p : Fin (n+1)→Plane, Function.Injective p ∧ univ.image p=X ∧
      (∀i j k,i<j → j<k → 0<delta (p i) (p j) (p k)) := by
  classical
  obtain ⟨t,sep⟩:=injective_axis X
  obtain ⟨o,ox,lo⟩:=X.exists_min_image (axis t) (card_pos.mp (by omega))
  let S:=X.erase o
  have smem {a : Plane} (ha : a∈S) : a≠o ∧ a∈X := mem_erase.mp ha
  have pos {a : Plane} (ha : a∈S) : 0<axis t a-axis t o := by
    have h:=smem ha
    exact sub_pos.mpr ((lo a h.2).lt_of_ne (fun e=>h.1 (sep ox h.2 e).symm))
  have slopeInj : Set.InjOn (slope t o) (S:Set Plane) := by
    intro a ha b hb eq
    by_contra ne
    have an:=smem ha
    have bn:=smem hb
    apply delta_ne gp ox an.2 bn.2 an.1 bn.1 ne
    have same := (div_eq_div_iff (pos ha).ne' (pos hb).ne').mp eq
    unfold axis at same
    unfold delta
    linarith only [same]
  let slopes:=S.image (slope t o)
  have four : slopes.card=n := by
    rw [show slopes=S.image (slope t o) from rfl,card_image_of_injOn slopeInj]
    exact (card_erase_of_mem ox).trans (by omega)
  let e:=slopes.orderEmbOfFin four
  have occ (i : Fin n) : ∃a∈S,slope t o a=e i :=
    mem_image.mp (slopes.orderEmbOfFin_mem four i)
  choose q hq eq using occ
  have sorted {i j : Fin n} (h : i<j) : slope t o (q i)<slope t o (q j) := by
    rw [eq i,eq j]
    exact e.strictMono h
  have rad {i j : Fin n} (h : i<j) : 0<delta o (q i) (q j) :=
    (slope_det t o _ _ (pos (hq i)) (pos (hq j))).mp (sorted h)
  have qi : Function.Injective q := by
    intro i j h
    exact e.injective ((eq i).symm.trans ((congrArg (slope t o) h).trans (eq j)))
  let p : Fin (n+1)→Plane:=Fin.cons o q
  have pi : Function.Injective p := Fin.cons_injective_of_injective
    (by rintro ⟨i,hi⟩;exact (smem (hq i)).1 hi) qi
  have sub : univ.image p ⊆ X := by
    intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ox
    · exact (smem (hq j)).2
  have im : univ.image p=X := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ pi,card]
    simp)
  refine ⟨p,pi,im,?_⟩
  intro i j k ij jk
  obtain ⟨j,rfl⟩:=Fin.exists_succ_eq_of_ne_zero (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le i) ij))
  obtain ⟨k,rfl⟩:=Fin.exists_succ_eq_of_ne_zero (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) jk))
  have jk':j<k := Fin.succ_lt_succ_iff.mp jk
  cases i using Fin.cases with
  | zero => exact rad jk'
  | succ i =>
    have ij':i<j := Fin.succ_lt_succ_iff.mp ij
    change 0<delta (q i) (q j) (q k)
    by_contra! neg
    have mem:=middle_mem (rad ij') (rad jk') (rad (ij'.trans jk')) neg
    apply extreme (q j) (smem (hq j)).2
    refine convexHull_mono ?_ mem
    intro x hx
    rcases hx with rfl|rfl|hx
    · exact mem_erase.mpr ⟨(smem (hq j)).1.symm,ox⟩
    · exact mem_erase.mpr ⟨qi.ne ij'.ne,(smem (hq i)).2⟩
    · rw [Set.mem_singleton_iff] at hx
      exact hx ▸ mem_erase.mpr ⟨qi.ne jk'.ne.symm,(smem (hq k)).2⟩

/-- The ordered labelled pentagon consumed by the chord lift. -/
theorem ordered_five {X : Finset Plane} (card : X.card=5)
    (gp : InGeneralPosition (X:Set Plane))
    (extreme : ∀x∈X,x∉convexHull ℝ (↑(X.erase x):Set Plane)) :
    ∃p : Fin 5→Plane, Function.Injective p ∧ univ.image p=X ∧
      ConvexChordLift.CCW (fun i=>toComplex (p i)) :=
  ordered_vertices (n:=4) card gp extreme

end ConvexFiveOrder
#print axioms ConvexFiveOrder.ordered_vertices
#print axioms ConvexFiveOrder.ordered_five
