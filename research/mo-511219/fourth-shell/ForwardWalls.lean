import ConflictWalls

/-! Clockwise orientation of the sides of a flip quadrilateral. -/
open Finset OMA.S_mo_511219 AssocCuts
namespace AssocFar

def atVertex {n : ℕ} (e : Diag n) (right : Bool) : Fin n :=
  if right then e.2 else e.1

def across {n : ℕ} (e : Diag n) (right : Bool) : Fin n :=
  if right then e.1 else e.2

def angularKey {n : ℕ} (v w : Fin n) : ℕ := if v<w then w.val else n+w.val

/-- The possible next incident edge in the clockwise order, starting at either endpoint. -/
def forward {n : ℕ} (e f : Diag n) (right : Bool) : Diag n :=
  if e.1<f.1 then (if right then (f.1,e.2) else (e.1,f.2))
  else (if right then (f.2,e.2) else (f.1,e.1))

theorem forward_increases {n : ℕ} {e f : Diag n} (ef : Crosses e f) (right : Bool) :
    ∃s : Bool, atVertex (forward e f right) s = atVertex e right ∧
      angularKey (atVertex e right) (across e right) <
        angularKey (atVertex e right) (across (forward e f right) s) := by
  rcases e with ⟨a,c⟩;rcases f with ⟨b,d⟩
  rcases ef with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · change a<b at ab
    change b<c at bc
    change c<d at cd
    cases right
    · exact ⟨false,by simp [forward,atVertex,ab], by
        simpa [forward,atVertex,across,angularKey,ab,ab.trans bc,(ab.trans bc).trans cd] using cd⟩
    · exact ⟨true,by simp [forward,atVertex,ab], by
        simp [forward,atVertex,across,angularKey,ab,(ab.trans bc).not_gt,bc.not_gt]⟩
  · change b<a at ba
    change a<d at ad
    change d<c at dc
    cases right
    · refine ⟨true,by simp [forward,atVertex,ba.not_gt],?_⟩
      simp [forward,atVertex,across,angularKey,ba.not_gt,ad.trans dc]
      omega
    · exact ⟨true,by simp [forward,atVertex,ba.not_gt], by
        simpa [forward,atVertex,across,angularKey,ba.not_gt,(ad.trans dc).not_gt,dc.not_gt] using ad⟩

private theorem quad_formula {n : ℕ} (e f : Diag n) : quadWalls e f =
    (if e.1<f.1 then {(e.1,f.1),(f.1,e.2),(e.2,f.2),(e.1,f.2)}
    else {(f.1,e.1),(e.1,f.2),(f.2,e.2),(f.1,e.2)}) := rfl

theorem forward_covers {n : ℕ} {e f b g : Diag n} (ef : Crosses e f) (bg : Crosses b g)
    (be : b∈quadWalls e f) (eb : e∈quadWalls b g) :
    b=forward e f false ∨ b=forward e f true ∨ e=forward b g false ∨ e=forward b g true := by
  rcases e with ⟨a,c⟩; rcases f with ⟨p,q⟩; rcases b with ⟨b,d⟩; rcases g with ⟨r,s⟩
  rcases ef with ⟨ap,pc,cq⟩|⟨pa,aq,qc⟩ <;> rcases bg with ⟨br,rd,ds⟩|⟨rb,bs,sd⟩
  all_goals
    simp only [quad_formula,forward,Bool.false_eq_true,if_false,if_true] at *
    split_ifs at * <;> try omega
    all_goals
      simp only [mem_insert,mem_singleton,Prod.mk.injEq,Fin.ext_iff] at *
      omega

end AssocFar
#print axioms AssocFar.forward_covers
