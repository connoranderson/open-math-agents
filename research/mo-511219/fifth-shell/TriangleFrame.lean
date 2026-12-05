import PolygonFrame
import RootTriangle

/-! A two-wall frame at the root triangle separates its left and right subpolygons. -/
open OMA.S_mo_511219 Finset AssocCuts
namespace AssocEnum.Root

def firstEmb (a b : ℕ) : Fin (a+2) ↪o Fin (a+b+3) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val,by have := i.isLt;omega⟩) (fun _ _ lt => lt)
def secondEmb (a b : ℕ) : Fin (b+2) ↪o Fin (a+b+3) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨a+1+i.val,by have := i.isLt;omega⟩)
    (fun i j lt => by change a+1+i.val<a+1+j.val;exact Nat.add_lt_add_left lt _)

def tip (a b : ℕ) : Fin (a+b+3) := ⟨a+1,by omega⟩
def last (a b : ℕ) : Fin (a+b+3) := ⟨a+b+2,by omega⟩
def wl (a b : ℕ) : Diag (a+b+3) := (0,tip a b)
def wr (a b : ℕ) : Diag (a+b+3) := (tip a b,last a b)
def walls (a b : ℕ) : Finset (Diag (a+b+3)) :=
  (if a=0 then ∅ else {wl a b}) ∪ (if b=0 then ∅ else {wr a b})

theorem mem_walls {a b : ℕ} {d : Diag (a+b+3)} : d∈walls a b ↔
    (a≠0 ∧ d=wl a b) ∨ (b≠0 ∧ d=wr a b) := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [walls,ha,hb]

theorem first_val (a b : ℕ) (x : Fin (a+2)) : (firstEmb a b x).val=x.val := rfl
theorem second_val (a b : ℕ) (x : Fin (b+2)) : (secondEmb a b x).val=a+1+x.val := rfl

macro "chord_arith" : tactic => `(tactic|
  (simp only [IsDiag,Crosses,Fin.lt_def,wl,wr,tip,last,Fin.val_zero,Prod.mk.injEq,Fin.ext_iff,
    lift_mk,first_val,second_val,Prod.fst,Prod.snd] at * <;> omega))

theorem classify {a b : ℕ} (d : Diag (a+b+3)) (hd : IsDiag _ d)
    (clear : ∀w∈walls a b,¬Crosses d w) :
    d∈walls a b ∨ (∃x,IsDiag (a+2) x ∧ lift (firstEmb a b) x=d) ∨
      ∃y,IsDiag (b+2) y ∧ lift (secondEmb a b) y=d := by
  rcases d with ⟨u,v⟩
  have uv := u.isLt
  have vv := v.isLt
  change u.val+2 ≤ v.val ∧ ¬(u.val=0 ∧ v.val+1=a+b+3) at hd
  by_cases lw : (u,v)=wl a b
  · exact .inl (mem_walls.mpr (.inl ⟨by chord_arith,lw⟩))
  by_cases rw : (u,v)=wr a b
  · exact .inl (mem_walls.mpr (.inr ⟨by chord_arith,rw⟩))
  by_cases l : v.val ≤ a+1
  · refine .inr (.inl ⟨(⟨u.val,by omega⟩,⟨v.val,by omega⟩),?_,rfl⟩)
    chord_arith
  have r : a+1 ≤ u.val := by
    by_contra! low
    by_cases uz : u.val=0
    · have hb : b≠0 := by omega
      have h := clear _ (mem_walls.mpr (.inr ⟨hb,rfl⟩))
      chord_arith
    · have ha : a≠0 := by omega
      have h := clear _ (mem_walls.mpr (.inl ⟨ha,rfl⟩))
      chord_arith
  refine .inr (.inr ⟨(⟨u.val-(a+1),by omega⟩,⟨v.val-(a+1),by omega⟩),?_,?_⟩)
  · chord_arith
  · apply Prod.ext <;> apply Fin.ext
    · change a+1+(u.val-(a+1))=u.val;omega
    · change a+1+(v.val-(a+1))=v.val;omega

def frame (a b : ℕ) : Frame (a+b+3) (a+2) (b+2) where
  left := firstEmb a b
  right := secondEmb a b
  walls := walls a b
  walls_ok := by
    intro w hw
    rcases mem_walls.mp hw with ⟨h,rfl⟩|⟨h,rfl⟩ <;> chord_arith
  walls_compat := by
    intro u hu v hv
    rcases mem_walls.mp hu with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      rcases mem_walls.mp hv with ⟨_,rfl⟩|⟨_,rfl⟩ <;> chord_arith
  left_ok := by
    rintro ⟨u,v⟩ h
    have _h := v.isLt;chord_arith
  right_ok := by
    rintro ⟨u,v⟩ h
    have _h := v.isLt;chord_arith
  left_clear := by
    rintro ⟨u,v⟩ hd w hw
    have _u := u.isLt;have _v := v.isLt
    rcases mem_walls.mp hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> chord_arith
  right_clear := by
    rintro ⟨u,v⟩ hd w hw
    have _u := u.isLt;have _v := v.isLt
    rcases mem_walls.mp hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> chord_arith
  separated := by
    rintro ⟨u,v⟩ hd ⟨x,y⟩ he
    have _u := u.isLt;have _v := v.isLt;chord_arith
  left_no_wall := by
    rintro ⟨u,v⟩ hd h
    have _v := v.isLt
    rcases mem_walls.mp h with ⟨_,eq⟩|⟨_,eq⟩ <;> chord_arith
  right_no_wall := by
    rintro ⟨u,v⟩ hd h
    have _v := v.isLt
    rcases mem_walls.mp h with ⟨_,eq⟩|⟨_,eq⟩ <;> chord_arith
  disjoint := by
    rintro ⟨u,v⟩ hd ⟨x,y⟩ he eq
    have _u := u.isLt;have _v := v.isLt;chord_arith
  classes := classify
end AssocEnum.Root
#print axioms AssocEnum.Root.frame
