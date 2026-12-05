import Erdos827Bound.FourInfiniteRadius
import Erdos827Bound.FourObstruction

/-! The exact weakest threshold when a collinear triple is assigned infinite radius. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace ErdosFourDirections

theorem noFourCollinear_of_gp {X : Finset Plane} (gp : InGeneralPosition (X:Set Plane)) :
    noFourCollinear X := by
  classical
  intro Q sub q4 col
  obtain ⟨T,tq,t3⟩:=exists_subset_card_eq (show 3≤Q.card by omega)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp t3
  have tx:=tq.trans sub
  have nc:=gp.1 (tx (show a∈({a,b,c}:Finset Plane) by simp))
    (tx (show b∈({a,b,c}:Finset Plane) by simp)) (tx (show c∈({a,b,c}:Finset Plane) by simp)) ab bc ac
  exact nc (col.subset (by simpa only [coe_insert,coe_singleton] using (coe_subset.mpr tq)))

def WeakGood (n : ℕ) : Prop :=
  ∀ X : Finset Plane,X.card=n → noFourCollinear X → NoFourConcyclic (X:Set Plane) →
    ∃Y⊆X,Y.card=4 ∧ Set.InjOn extendedRadius (↑(Y.powersetCard 3):Set (Finset Plane))

theorem weak_seven_isLeast (excluded : WeakSevenPoints → False) :
    IsLeast {n | WeakGood n} 7 := by
  constructor
  · intro X seven lines circles
    obtain ⟨Y,ys,y4,distinct⟩:=weak_upper_of_no_seven excluded X seven lines circles
    exact ⟨Y,ys,y4,(distinct_iff_extended y4 (lines Y ys y4)).mp distinct⟩
  · intro n good
    apply Six.seven_le_n_four.trans
    apply Erdos827.n_le
    intro X sz gp
    have lines:=noFourCollinear_of_gp gp
    obtain ⟨Y,ys,y4,distinct⟩:=good X sz lines gp.2
    exact ⟨Y,ys,y4,(distinct_iff_extended y4 (lines Y ys y4)).mpr distinct⟩

#print axioms weak_seven_isLeast
end ErdosFourDirections
