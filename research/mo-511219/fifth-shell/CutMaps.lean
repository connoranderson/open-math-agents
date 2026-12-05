import PolygonCut

open Classical Finset OMA.S_mo_511219
namespace AssocCuts.Cut
variable {n : ℕ} (C : Cut n)

def inProj : Fin n →o Fin C.iSize where
  toFun x := ⟨min (x.val-C.l.val) (C.r.val-C.l.val),by dsimp [iSize];omega⟩
  monotone' := by
    intro x y h
    change min (x.val-C.l.val) (C.r.val-C.l.val) ≤ min (y.val-C.l.val) (C.r.val-C.l.val)
    exact min_le_min_right _ (Nat.sub_le_sub_right h _)

def outProj : Fin n →o Fin C.oSize where
  toFun x := ⟨if x.val≤C.l.val then x.val else if x.val<C.r.val then C.l.val else x.val-C.gap,by
    have := C.ordered;have := C.r.isLt;have := x.isLt
    dsimp only [oSize,gap];split_ifs <;> omega⟩
  monotone' := by
    intro x y h
    change (if x.val≤C.l.val then x.val else if x.val<C.r.val then C.l.val else x.val-C.gap) ≤
      (if y.val≤C.l.val then y.val else if y.val<C.r.val then C.l.val else y.val-C.gap)
    have xy : x.val≤y.val := h
    have := C.ordered
    dsimp only [gap];split_ifs <;> omega

@[simp] theorem inProj_val (x : Fin n) : (C.inProj x).val=min (x.val-C.l.val) (C.r.val-C.l.val) := rfl
@[simp] theorem outProj_val (x : Fin n) : (C.outProj x).val=
    if x.val≤C.l.val then x.val else if x.val<C.r.val then C.l.val else x.val-C.gap := rfl

@[simp] theorem inProj_inside (v : Fin C.iSize) : C.inProj (C.inside v)=v := by
  apply Fin.ext
  have := v.isLt
  dsimp only [iSize] at this
  simp only [inProj_val,inside_val]
  omega

@[simp] theorem outProj_outside (v : Fin C.oSize) : C.outProj (C.outside v)=v := by
  apply Fin.ext
  have := C.ordered
  simp only [outProj_val,outside_val,gap]
  split_ifs <;> omega

theorem exclusive_projections (u v : Diag n) :
    ¬(Crosses (C.inProj u.1,C.inProj u.2) (C.inProj v.1,C.inProj v.2) ∧
      Crosses (C.outProj u.1,C.outProj u.2) (C.outProj v.1,C.outProj v.2)) := by
  have interior {x y z : Fin n} (lt : C.inProj x<C.inProj y) (gt : C.inProj y<C.inProj z) :
      C.l.val<y.val ∧ y.val<C.r.val := by
    simp only [Fin.lt_def,inProj_val] at lt gt
    omega
  have constant {x : Fin n} (h : C.l.val<x.val ∧ x.val<C.r.val) : (C.outProj x).val=C.l.val := by
    simp [outProj_val,not_le.mpr h.1,h.2]
  rintro ⟨a,b⟩
  rcases a with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  all_goals
    have first:=constant (interior h1 h2)
    have second:=constant (interior h2 h3)
    simp only [Crosses,Fin.lt_def] at b
    omega

end AssocCuts.Cut
#print axioms AssocCuts.Cut.exclusive_projections
