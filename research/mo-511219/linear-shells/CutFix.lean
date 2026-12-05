import CutMaps
import FrameCard

open Classical Finset OMA.S_mo_511219
namespace AssocCuts.Cut
variable {n : ℕ} (C : Cut n)

private theorem boundary_invalid {m : ℕ} {a b : Fin m}
    (ha : a.val=0 ∨ a.val+1=m) (hb : b.val=0 ∨ b.val+1=m) : ¬IsDiag m (a,b) := by
  simp only [IsDiag]
  omega

private theorem far_in {x : Fin n} (hx : x.val≤C.l.val ∨ C.r.val≤x.val) :
    (C.inProj x).val=0 ∨ (C.inProj x).val+1=C.iSize := by
  simp only [inProj_val,iSize]
  omega

private theorem far_out {x : Fin n} (hx : C.l.val≤x.val ∧ x.val≤C.r.val) :
    (C.outProj x).val=C.l.val ∨ (C.outProj x).val=C.l.val+1 := by
  have := C.ordered
  simp only [outProj_val,gap]
  split_ifs <;> omega

private theorem wall_in (w) (hw : w∈C.walls) : ¬IsDiag C.iSize (C.inProj w.1,C.inProj w.2) := by
  obtain ⟨rfl,_⟩:=(C.mem_walls w).mp hw
  exact boundary_invalid (C.far_in (.inl le_rfl)) (C.far_in (.inr le_rfl))

private theorem wall_out (w) (hw : w∈C.walls) : ¬IsDiag C.oSize (C.outProj w.1,C.outProj w.2) := by
  obtain ⟨rfl,_⟩:=(C.mem_walls w).mp hw
  have := C.ordered
  simp only [chord,IsDiag,outProj_val,gap]
  split_ifs <;> omega

theorem in_fix (A : Tri C.iSize) (B : Tri C.oSize) :
    (((C.frame.joined A B).image (fun d=>(C.inProj d.1,C.inProj d.2))).filter (IsDiag C.iSize))=A.val := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hit,ok⟩:=mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hit
    rcases (C.frame.mem_joined ..).mp hw with wall|⟨p,hp,rfl⟩|⟨p,_,rfl⟩
    · exact False.elim (C.wall_in _ wall ok)
    · change (C.inProj (C.inside p.1),C.inProj (C.inside p.2))∈A.val
      simpa only [inProj_inside,Prod.mk.eta] using hp
    · exact False.elim (boundary_invalid (C.far_in (C.out_bounds p.1)) (C.far_in (C.out_bounds p.2)) ok)
  · intro h
    refine mem_filter.mpr ⟨mem_image.mpr ⟨lift C.inside x,(C.frame.mem_joined ..).mpr (.inr (.inl ⟨x,h,rfl⟩)),?_⟩,A.prop.1 _ h⟩
    change (C.inProj (C.inside x.1),C.inProj (C.inside x.2))=x
    simp

theorem out_fix (A : Tri C.iSize) (B : Tri C.oSize) :
    (((C.frame.joined A B).image (fun d=>(C.outProj d.1,C.outProj d.2))).filter (IsDiag C.oSize))=B.val := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hit,ok⟩:=mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hit
    rcases (C.frame.mem_joined ..).mp hw with wall|⟨p,_,rfl⟩|⟨p,hp,rfl⟩
    · exact False.elim (C.wall_out _ wall ok)
    · have lo:=C.far_out (C.in_bounds p.1)
      have hi:=C.far_out (C.in_bounds p.2)
      change (C.outProj (C.inside p.1)).val+2≤(C.outProj (C.inside p.2)).val ∧ _ at ok
      omega
    · change (C.outProj (C.outside p.1),C.outProj (C.outside p.2))∈B.val
      simpa only [outProj_outside,Prod.mk.eta] using hp
  · intro h
    refine mem_filter.mpr ⟨mem_image.mpr ⟨lift C.outside x,(C.frame.mem_joined ..).mpr (.inr (.inr ⟨x,h,rfl⟩)),?_⟩,B.prop.1 _ h⟩
    change (C.outProj (C.outside x.1),C.outProj (C.outside x.2))=x
    simp

end AssocCuts.Cut
#print axioms AssocCuts.Cut.in_fix
#print axioms AssocCuts.Cut.out_fix
