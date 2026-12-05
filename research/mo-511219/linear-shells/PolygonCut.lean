import PolygonFrame

open OMA.S_mo_511219
namespace AssocCuts

structure Cut (n : ℕ) where
  l : Fin n
  r : Fin n
  ordered : l.val < r.val

namespace Cut
variable {n : ℕ} (C : Cut n)

abbrev iSize := C.r.val-C.l.val+1
abbrev gap := C.r.val-C.l.val-1
abbrev oSize := n-C.gap

def inside : Fin C.iSize ↪o Fin n := OrderEmbedding.ofStrictMono
  (fun x => ⟨C.l.val+x.val,by have := x.isLt;have := C.r.isLt;have := C.ordered;dsimp [iSize] at *;omega⟩)
  (fun x y h => by change C.l.val+x.val < C.l.val+y.val;exact Nat.add_lt_add_left h _)

def outside : Fin C.oSize ↪o Fin n := OrderEmbedding.ofStrictMono
  (fun x => ⟨if x.val ≤ C.l.val then x.val else x.val+C.gap,by
    have := x.isLt; have := C.l.isLt; have := C.r.isLt;have := C.ordered
    dsimp [oSize,gap] at *;split_ifs <;> omega⟩)
  (fun x y h => by
    change (if x.val ≤ C.l.val then x.val else x.val+C.gap) < (if y.val ≤ C.l.val then y.val else y.val+C.gap)
    have xy : x.val < y.val:=h
    split_ifs <;> omega)

@[simp] theorem inside_val (x : Fin C.iSize) : (C.inside x).val=C.l.val+x.val := rfl
@[simp] theorem outside_val (x : Fin C.oSize) : (C.outside x).val=if x.val ≤ C.l.val then x.val else x.val+C.gap := rfl

theorem in_bounds (x : Fin C.iSize) : C.l.val ≤ (C.inside x).val ∧ (C.inside x).val ≤ C.r.val := by
  have := x.isLt;have := C.ordered;dsimp [iSize] at *;omega

theorem out_bounds (x : Fin C.oSize) : (C.outside x).val ≤ C.l.val ∨ C.r.val ≤ (C.outside x).val := by
  rw [outside_val];dsimp [gap];split_ifs <;> omega

theorem inside_of (x : Fin n) (lo : C.l.val ≤ x.val) (hi : x.val ≤ C.r.val) : ∃p,C.inside p=x := by
  let p : Fin C.iSize:=⟨x.val-C.l.val,by dsimp [iSize];omega⟩
  exact ⟨p,Fin.ext (by rw [inside_val];dsimp only [p];omega)⟩

theorem outside_of (x : Fin n) (side : x.val ≤ C.l.val ∨ C.r.val ≤ x.val) : ∃p,C.outside p=x := by
  have order:=C.ordered
  have xn:=x.isLt
  have rn:=C.r.isLt
  by_cases h : x.val ≤ C.l.val
  · let p : Fin C.oSize:=⟨x.val,by dsimp [oSize,gap];omega⟩
    exact ⟨p,Fin.ext (by rw [outside_val,if_pos h])⟩
  · let p : Fin C.oSize:=⟨x.val-C.gap,by dsimp [oSize,gap];omega⟩
    exact ⟨p,Fin.ext (by rw [outside_val];dsimp only [p,gap];split_ifs <;> omega)⟩

def chord : Diag n := (C.l,C.r)

noncomputable def walls : Finset (Diag n) := by
  classical
  exact ({C.chord}:Finset _).filter (IsDiag n)

theorem mem_walls (d : Diag n) : d∈C.walls ↔ d=C.chord ∧ IsDiag n d := by
  classical
  simp [walls]

theorem inside_ok (x : Diag C.iSize) :
    IsDiag C.iSize x ↔ IsDiag n (lift C.inside x) ∧ lift C.inside x ≠ C.chord := by
  rcases x with ⟨a,b⟩
  have ha:=a.isLt;have hb:=b.isLt;have hl:=C.l.isLt;have hr:=C.r.isLt;have ho:=C.ordered
  simp only [IsDiag,lift_mk,chord,ne_eq,Prod.mk.injEq,Fin.ext_iff,inside_val,iSize] at *
  omega

theorem outside_ok (x : Diag C.oSize) :
    IsDiag C.oSize x ↔ IsDiag n (lift C.outside x) ∧ lift C.outside x ≠ C.chord := by
  rcases x with ⟨a,b⟩
  have ha:=a.isLt;have hb:=b.isLt;have hl:=C.l.isLt;have hr:=C.r.isLt;have ho:=C.ordered
  simp only [IsDiag,lift_mk,chord,ne_eq,Prod.mk.injEq,Fin.ext_iff,outside_val,oSize,gap] at *
  split_ifs <;> omega

theorem inside_clear (x : Diag C.iSize) : ¬Crosses (lift C.inside x) C.chord := by
  rcases x with ⟨a,b⟩;have h1:=C.in_bounds a;have h2:=C.in_bounds b
  simp only [Crosses,lift_mk,chord,Fin.lt_def];omega

theorem outside_clear (x : Diag C.oSize) : ¬Crosses (lift C.outside x) C.chord := by
  rcases x with ⟨a,b⟩;have h1:=C.out_bounds a;have h2:=C.out_bounds b
  simp only [Crosses,lift_mk,chord,Fin.lt_def];omega

theorem apart (x : Diag C.iSize) (y : Diag C.oSize) :
    ¬Crosses (lift C.inside x) (lift C.outside y) := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  have h1:=C.in_bounds a;have h2:=C.in_bounds b;have h3:=C.out_bounds c;have h4:=C.out_bounds d
  simp only [Crosses,lift_mk,Fin.lt_def];omega

theorem distinct (x : Diag C.iSize) (hx : IsDiag C.iSize x) (y : Diag C.oSize) :
    lift C.inside x≠lift C.outside y := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  have h1:=C.in_bounds a;have h2:=C.in_bounds b;have h3:=C.out_bounds c;have h4:=C.out_bounds d
  have ok:=(C.inside_ok _).mp hx
  simp only [IsDiag,lift_mk,Prod.mk.injEq,Fin.ext_iff,chord,ne_eq] at ok ⊢
  omega

theorem classes (d : Diag n) (hd : IsDiag n d) (clear : ∀w∈C.walls,¬Crosses d w) :
    d∈C.walls ∨ (∃x,IsDiag C.iSize x ∧ lift C.inside x=d) ∨ (∃y,IsDiag C.oSize y ∧ lift C.outside y=d) := by
  by_cases same : d=C.chord
  · exact .inl ((C.mem_walls d).mpr ⟨same,hd⟩)
  have cross : ¬Crosses d C.chord := by
    intro h
    have hc : IsDiag n C.chord := by
      obtain ⟨u,v⟩:=d
      have hu:=u.isLt;have hv:=v.isLt;have hl:=C.l.isLt;have hr:=C.r.isLt
      simp only [Crosses,chord,IsDiag,Fin.lt_def] at h ⊢
      omega
    exact clear _ ((C.mem_walls _).mpr ⟨rfl,hc⟩) h
  rcases d with ⟨p,q⟩
  by_cases inside : C.l.val ≤ p.val ∧ q.val ≤ C.r.val
  · have order : p.val+2 ≤ q.val:=hd.1
    obtain ⟨x,hx⟩:=C.inside_of p inside.1 (by omega)
    obtain ⟨y,hy⟩:=C.inside_of q (by omega) inside.2
    have e : lift C.inside (x,y)=(p,q):=by simp [hx,hy]
    exact .inr (.inl ⟨(x,y),(C.inside_ok _).mpr (e.symm ▸ ⟨hd,same⟩),e⟩)
  · have ord : p.val+2 ≤ q.val:=hd.1
    simp only [Crosses,chord,Fin.lt_def] at cross
    obtain ⟨x,hx⟩:=C.outside_of p (by omega)
    obtain ⟨y,hy⟩:=C.outside_of q (by omega)
    have e : lift C.outside (x,y)=(p,q):=by simp [hx,hy]
    exact .inr (.inr ⟨(x,y),(C.outside_ok _).mpr (e.symm ▸ ⟨hd,same⟩),e⟩)

noncomputable def frame : Frame n C.iSize C.oSize where
  left:=C.inside
  right:=C.outside
  walls:=C.walls
  walls_ok:=fun d h => ((C.mem_walls d).mp h).2
  walls_compat:=by
    intro a ha b hb
    rw [((C.mem_walls a).mp ha).1,((C.mem_walls b).mp hb).1]
    simp [Crosses,chord]
  left_ok:=fun x hx => ((C.inside_ok x).mp hx).1
  right_ok:=fun x hx => ((C.outside_ok x).mp hx).1
  left_clear:=fun x _ w hw => ((C.mem_walls w).mp hw).1.symm ▸ C.inside_clear x
  right_clear:=fun x _ w hw => ((C.mem_walls w).mp hw).1.symm ▸ C.outside_clear x
  separated:=fun x _ y _ => C.apart x y
  left_no_wall:=fun x hx hw => ((C.inside_ok x).mp hx).2 (((C.mem_walls _).mp hw).1)
  right_no_wall:=fun x hx hw => ((C.outside_ok x).mp hx).2 (((C.mem_walls _).mp hw).1)
  disjoint:=fun x hx y _ => C.distinct x hx y
  classes:=C.classes

end Cut
end AssocCuts
