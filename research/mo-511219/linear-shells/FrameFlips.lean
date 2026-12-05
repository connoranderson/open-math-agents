import OrderedFlips
import DissectionGraph

open Classical Finset OMA.S_mo_511219 EarDistance AssocFar
namespace AssocCuts.Frame
variable {n a b : ℕ} (E : Frame n a b)

theorem replacement_left (A : Tri a) (B : Tri b) {x : Diag a} (hx : x∈A.val) :
    replacement (E.equiv (A,B)).1 (lift E.left x)=lift E.left (replacement A x) := by
  have xv:=A.prop.1 x hx
  have fv:=valid_of_cross ((exclusive A x hx x hx).mpr rfl)
  apply replacement_of_exclusive ((E.in_left xv A B).mpr hx)
  intro z hz
  rcases (E.mem_joined A B z).mp hz with wall|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact ⟨fun c=>(E.left_clear _ fv _ wall c).elim,fun eq=>(E.left_no_wall _ xv (eq ▸ wall)).elim⟩
  · rw [lift_cross,exclusive A x hx p hp]
    exact (lift E.left).injective.eq_iff.symm
  · exact ⟨fun c=>(E.separated _ fv _ (B.prop.1 p hp) c).elim,fun eq=>(E.disjoint _ xv _ (B.prop.1 p hp) eq.symm).elim⟩

theorem replacement_right (A : Tri a) (B : Tri b) {x : Diag b} (hx : x∈B.val) :
    replacement (E.equiv (A,B)).1 (lift E.right x)=lift E.right (replacement B x) := by
  have xv:=B.prop.1 x hx
  have fv:=valid_of_cross ((exclusive B x hx x hx).mpr rfl)
  apply replacement_of_exclusive ((E.in_right xv A B).mpr hx)
  intro z hz
  rcases (E.mem_joined A B z).mp hz with wall|⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact ⟨fun c=>(E.right_clear _ fv _ wall c).elim,fun eq=>(E.right_no_wall _ xv (eq ▸ wall)).elim⟩
  · exact ⟨fun c=>(E.separated _ (A.prop.1 p hp) _ fv c.symm).elim,fun eq=>(E.disjoint _ (A.prop.1 p hp) _ xv eq).elim⟩
  · rw [lift_cross,exclusive B x hx p hp]
    exact (lift E.right).injective.eq_iff.symm

theorem inter_side_clear (A : Tri a) (B : Tri b) {x : Diag a} (hx : x∈A.val) {y : Diag b} (hy : y∈B.val) :
    ¬Crosses (replacement (E.equiv (A,B)).1 (lift E.left x)) (replacement (E.equiv (A,B)).1 (lift E.right y)) := by
  rw [E.replacement_left A B hx,E.replacement_right A B hy]
  exact E.separated _ (valid_of_cross ((exclusive A x hx x hx).mpr rfl)) _ 
    (valid_of_cross ((exclusive B y hy y hy).mpr rfl))

end AssocCuts.Frame
#print axioms AssocCuts.Frame.replacement_left
#print axioms AssocCuts.Frame.replacement_right
