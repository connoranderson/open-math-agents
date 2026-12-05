import Erdos827Bound.FourGeometry
/-! Finite-radius witnesses on a non-rainbow quartet, allowing collinear triples. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
namespace ErdosFourDirections
set_option maxHeartbeats 1200000

def equalFiniteRadii (T U : Finset Plane) := ∃r : ℝ,OnCircleOfRadius T r ∧ OnCircleOfRadius U r

theorem finite_quartet {a b c d : Plane}
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (bad : ¬HasDistinctCircumradii {a,b,c,d}) :
    equalFiniteRadii {a,b,c} {a,b,d} ∨ equalFiniteRadii {a,b,c} {a,c,d} ∨
    equalFiniteRadii {a,b,d} {a,c,d} ∨ equalFiniteRadii {a,b,c} {b,c,d} ∨
    equalFiniteRadii {a,b,d} {b,c,d} ∨ equalFiniteRadii {a,c,d} {b,c,d} := by
  classical
  unfold HasDistinctCircumradii at bad
  push Not at bad
  obtain ⟨T,ht,U,hu,t3,u3,neq,r,tr,ur⟩:=bad
  have dir : equalFiniteRadii T U := ⟨r,tr,ur⟩
  have inv : equalFiniteRadii U T := ⟨r,ur,tr⟩
  rcases faces ab ac ad bc bd cd ht t3 with rfl|rfl|rfl|rfl <;>
    rcases faces ab ac ad bc bd cd hu u3 with rfl|rfl|rfl|rfl <;> first
    | exact (neq rfl).elim
    | exact Or.inl dir
    | exact Or.inl inv
    | exact Or.inr (Or.inl dir)
    | exact Or.inr (Or.inl inv)
    | exact Or.inr (Or.inr (Or.inl dir))
    | exact Or.inr (Or.inr (Or.inl inv))
    | exact Or.inr (Or.inr (Or.inr (Or.inl dir)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl inv)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl dir))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl inv))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dir)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (inv)))))

theorem rad_of_realized {T : Finset Plane} (t3 : T.card=3) {r : ℝ} (onC : OnCircleOfRadius T r) :
    rad T=r := by
  classical
  have existsR : ∃s,OnCircleOfRadius T s:=⟨r,onC⟩
  unfold rad
  rw [dif_pos existsR]
  exact radius_unique t3 existsR.choose_spec onC

theorem equalFiniteRadii.eq {T U : Finset Plane} (w : equalFiniteRadii T U) (t3 : T.card=3) (u3 : U.card=3) :
    rad T=rad U := by
  obtain ⟨r,t,u⟩:=w
  exact (rad_of_realized t3 t).trans (rad_of_realized u3 u).symm

def noFourCollinear (X : Finset Plane) : Prop := ∀ Q⊆X,Q.card=4 → ¬Collinear ℝ (Q:Set Plane)

structure WeakSevenPoints where
  p : Fin 7 → Plane
  inj : Function.Injective p
  noLine : noFourCollinear (Finset.univ.image p)
  noCircle : NoFourConcyclic ((Finset.univ.image p : Finset Plane):Set Plane)
  bad : ∀ Y ⊆ Finset.univ.image p, Y.card=4 → ¬HasDistinctCircumradii Y

theorem WeakSevenPoints.finite_quartet (m : WeakSevenPoints) {a b c d : Fin 7}
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    equalFiniteRadii {m.p a,m.p b,m.p c} {m.p a,m.p b,m.p d} ∨
    equalFiniteRadii {m.p a,m.p b,m.p c} {m.p a,m.p c,m.p d} ∨
    equalFiniteRadii {m.p a,m.p b,m.p d} {m.p a,m.p c,m.p d} ∨
    equalFiniteRadii {m.p a,m.p b,m.p c} {m.p b,m.p c,m.p d} ∨
    equalFiniteRadii {m.p a,m.p b,m.p d} {m.p b,m.p c,m.p d} ∨
    equalFiniteRadii {m.p a,m.p c,m.p d} {m.p b,m.p c,m.p d} := by
  have h (i : Fin 7) : m.p i∈univ.image m.p:=mem_image_of_mem _ (mem_univ _)
  apply ErdosFourDirections.finite_quartet (m.inj.ne ab) (m.inj.ne ac) (m.inj.ne ad) (m.inj.ne bc)
    (m.inj.ne bd) (m.inj.ne cd)
  apply m.bad
  · exact insert_subset (h a) (insert_subset (h b) (insert_subset (h c) (singleton_subset_iff.mpr (h d))))
  · simp [m.inj.ne ab,m.inj.ne ac,m.inj.ne ad,m.inj.ne bc,m.inj.ne bd,m.inj.ne cd]

theorem weak_upper_of_no_seven (excluded : WeakSevenPoints → False)
    (X : Finset Plane) (size : X.card=7) (noLine : noFourCollinear X) (noCircle : NoFourConcyclic (X:Set Plane)) :
    ∃Y⊆X,Y.card=4 ∧ HasDistinctCircumradii Y := by
  classical
  by_contra! bad
  let e:=X.equivFinOfCardEq size
  let p (i : Fin 7) : Plane:=(e.symm i).1
  have inj : Function.Injective p:=Subtype.val_injective.comp e.symm.injective
  have im : univ.image p=X := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      exact (e.symm i).2
    · intro hx
      exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  exact excluded ⟨p,inj,im ▸ noLine,im ▸ noCircle,im ▸ bad⟩

#print axioms finite_quartet
#print axioms equalFiniteRadii.eq
#print axioms WeakSevenPoints.finite_quartet
#print axioms weak_upper_of_no_seven
end ErdosFourDirections
