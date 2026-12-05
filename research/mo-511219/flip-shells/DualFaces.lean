import ConflictWalls
import ShellFibers
import RootTriangle

/-! Triangular faces and the sides of the two triangles adjacent to a diagonal. -/
open Finset OMA.S_mo_511219 EarDistance AssocCuts AssocFar
namespace AssocDual
variable {n : ℕ}
def present (T : Tri n) (d : Diag n) : Prop := IsDiag n d → d∈T.val

def triangle (T : Tri n) (x : Fin n × Fin n × Fin n) : Prop :=
  x.1<x.2.1 ∧ x.2.1<x.2.2 ∧ present T (x.1,x.2.1) ∧
    present T (x.2.1,x.2.2) ∧ present T (x.1,x.2.2)

abbrev Face (T : Tri n) := {x : Fin n × Fin n × Fin n // triangle T x}

noncomputable instance (T : Tri n) : Fintype (Face T) := by
  classical
  unfold Face
  infer_instance

def sides {T : Tri n} (F : Face T) : Finset (Diag n) :=
  {(F.1.1,F.1.2.1),(F.1.2.1,F.1.2.2),(F.1.1,F.1.2.2)}
def base {T : Tri n} (F : Face T) : Diag n := (F.1.1,F.1.2.2)
def width {T : Tri n} (F : Face T) := F.1.2.2.val-F.1.1.val

theorem base_side {T : Tri n} (F : Face T) : base F∈sides F := by simp [base,sides]

theorem present_clear {T : Tri n} {d f : Diag n} (x : present T d) (y : present T f) :
    ¬Crosses d f := fun hit=>T.prop.2.1 d (x (valid_of_cross hit)) f (y (valid_of_cross hit.symm)) hit

theorem present_of_side {T : Tri n} (F : Face T) {d : Diag n} (mem : d∈sides F) :
    present T d := by
  simp only [sides,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact F.prop.2.2.1
  · exact F.prop.2.2.2.1
  · exact F.prop.2.2.2.2

theorem base_injective (T : Tri n) : Function.Injective (@base n T) := by
  rintro ⟨⟨a,k,b⟩,h⟩ ⟨⟨a',l,b'⟩,h'⟩ eq
  change (a,b)=(a',b') at eq
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
  obtain ⟨ak,kb,akp,kbp,_⟩:=h
  obtain ⟨al,lb,alp,lbp,_⟩:=h'
  rcases lt_trichotomy k l with kl|rfl|lk
  · exact (present_clear alp kbp (Or.inl ⟨ak,kl,lb⟩)).elim
  · rfl
  · exact (present_clear akp lbp (Or.inl ⟨al,lk,kb⟩)).elim

private theorem walls_present_aux {T : Tri n} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (clear : ∀z∈T.val,¬Crosses (a,c) z ∧ (Crosses (b,d) z → z=(a,c)))
    {w : Diag n} (hw : w∈({(a,b),(b,c),(c,d),(a,d)} : Finset _)) : present T w := by
  intro legal
  by_contra out
  obtain ⟨z,hz,hit⟩:=T.prop.2.2 w legal out
  obtain ⟨noc,only⟩:=clear z hz
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl <;>
    (have cross : Crosses (b,d) z := by simp only [Crosses,Fin.lt_def] at *;omega) <;>
    (rw [only cross] at hit; simp only [Crosses,Fin.lt_def] at *;omega)

private theorem walls_present_rev {T : Tri n} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (clear : ∀z∈T.val,¬Crosses (b,d) z ∧ (Crosses (a,c) z → z=(b,d)))
    {w : Diag n} (hw : w∈({(a,b),(b,c),(c,d),(a,d)} : Finset _)) : present T w := by
  intro legal
  by_contra out
  obtain ⟨z,hz,hit⟩:=T.prop.2.2 w legal out
  obtain ⟨noc,only⟩:=clear z hz
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl <;>
    (have cross : Crosses (a,c) z := by simp only [Crosses,Fin.lt_def] at *;omega) <;>
    (rw [only cross] at hit; simp only [Crosses,Fin.lt_def] at *;omega)

theorem quad_formula (e f : Diag n) : quadWalls e f =
    (if e.1<f.1 then {(e.1,f.1),(f.1,e.2),(e.2,f.2),(e.1,f.2)}
    else {(f.1,e.1),(e.1,f.2),(f.2,e.2),(f.1,e.2)}) := rfl

theorem quad_present {T : Tri n} {e : Diag n} (he : e∈T.val) {s : Diag n}
    (hs : s∈quadWalls e (replacement T e)) : present T s := by
  generalize hf : replacement T e=f at hs
  have cross := ((exclusive T e he e he).2 rfl).symm
  have only := fun z hz=>(exclusive T e he z hz).1
  rw [hf] at cross only
  obtain ⟨a,c⟩:=e;obtain ⟨b,d⟩:=f
  rcases cross with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · apply walls_present_aux ab bc cd (fun z hz=>⟨T.prop.2.1 _ he z hz,only z hz⟩)
    simpa only [quad_formula,if_pos ab] using hs
  · apply walls_present_rev ba ad dc (fun z hz=>⟨T.prop.2.1 _ he z hz,only z hz⟩)
    simpa only [quad_formula,if_neg (not_lt.mpr ba.le)] using hs

end AssocDual
