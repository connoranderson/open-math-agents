import ResidualPieces
import FrameFlips

open Classical Finset OMA.S_mo_511219 AssocFar
namespace AssocCuts

/-- A nonempty marked set is connected when every bipartition has a conflicting pair across it. -/
def linked {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : Prop :=
  S.Nonempty ∧ ∀L R : Finset (Diag n),L∪R=S → Disjoint L R → L.Nonempty → R.Nonempty →
    ∃x∈L,∃y∈R,Crosses (replacement T x) (replacement T y)

structure FaceModel {n m : ℕ} (T : Tri n) (U : Tri m) (f : Diag m ↪ Diag n) : Prop where
  inside : ∀x∈U.val,f x∈T.val
  conflicts : ∀x∈U.val,∀y∈U.val,Crosses (replacement T (f x)) (replacement T (f y)) ↔
    Crosses (replacement U x) (replacement U y)
  prof : ∀S⊆U.val,profile T (S.map f)=profile U S

theorem FaceModel.trans {n m r : ℕ} {T : Tri n} {U : Tri m} {V : Tri r}
    {f : Diag m ↪ Diag n} {g : Diag r ↪ Diag m} (a : FaceModel T U f) (b : FaceModel U V g) :
    FaceModel T V (g.trans f) where
  inside x hx := a.inside _ (b.inside x hx)
  conflicts x hx y hy := (a.conflicts _ (b.inside x hx) _ (b.inside y hy)).trans (b.conflicts x hx y hy)
  prof S h := by
    rw [←map_map]
    have sub : S.map g⊆U.val := by
      intro u hu;obtain ⟨z,hz,rfl⟩:=mem_map.mp hu;exact b.inside _ (h hz)
    exact (a.prof _ sub).trans (b.prof S h)

theorem FaceModel.linked_of_map {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n}
    (model : FaceModel T U f) {S : Finset (Diag m)} (sub : S⊆U.val) (h : linked T (S.map f)) : linked U S := by
  refine ⟨map_nonempty.mp h.1,?_⟩
  intro L R eq dis l r
  obtain ⟨p,hp,q,hq,c⟩:=h.2 (L.map f) (R.map f) (by rw [←map_union,eq]) ((disjoint_map _).mpr dis) l.map r.map
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hp
  obtain ⟨y,hy,rfl⟩:=mem_map.mp hq
  exact ⟨x,hx,y,hy,(model.conflicts x (sub (eq ▸ mem_union_left _ hx)) y (sub (eq ▸ mem_union_right _ hy))).mp c⟩

namespace Cut
variable {n : ℕ} (C : Cut n)

theorem model_left (A : Tri C.iSize) (B : Tri C.oSize) :
    FaceModel (C.frame.equiv (A,B)).1 A (lift C.inside) where
  inside x hx := (C.frame.in_left (A.prop.1 x hx) ..).mpr hx
  conflicts x hx y hy := by
    rw [show lift C.inside=lift C.frame.left from rfl,C.frame.replacement_left A B hx,C.frame.replacement_left A B hy,lift_cross]
  prof S hs := by
    have p:=C.profile_product A B hs (empty_subset B.val)
    change profile _ (S.map (lift C.frame.left))=profile A S
    simpa only [Frame.lifted,map_empty,union_empty,profile_empty,mul_one] using p

theorem model_right (A : Tri C.iSize) (B : Tri C.oSize) :
    FaceModel (C.frame.equiv (A,B)).1 B (lift C.outside) where
  inside x hx := (C.frame.in_right (B.prop.1 x hx) ..).mpr hx
  conflicts x hx y hy := by
    rw [show lift C.outside=lift C.frame.right from rfl,C.frame.replacement_right A B hx,C.frame.replacement_right A B hy,lift_cross]
  prof R hr := by
    have p:=C.profile_product A B (empty_subset A.val) hr
    change profile _ (R.map (lift C.frame.right))=profile B R
    simpa only [Frame.lifted,map_empty,empty_union,profile_empty,one_mul] using p

end Cut
end AssocCuts
#print axioms AssocCuts.Cut.model_left
#print axioms AssocCuts.Cut.model_right
