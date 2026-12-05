import TriangleFrame
import FrameCard
import FanRecurrence
/-! The root-triangle walls select exactly one tip, and the right side contributes one unit per triangle. -/
open Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocEnum.Root

theorem has_walls {a b : ℕ} (U : Tri (a+b+3)) :
    (frame a b).walls⊆U.val ↔ Tip U (tip a b) := by
  constructor
  · intro on
    have hi : (tip a b).val+1<a+b+3 := by dsimp [tip];omega
    refine ⟨by dsimp [tip];omega,hi,?_,?_⟩
    · by_cases ha : a=0
      · left;simp [ha,tip]
      · exact Or.inr (on (mem_walls.mpr (.inl ⟨ha,rfl⟩)))
    · intro j hj
      have d := U.prop.1 _ hj
      change 0+2≤j.val ∧ ¬(0=0 ∧ j.val+1=a+b+3) at d
      have fin := j.isLt
      by_contra! less
      have hb : b≠0 := by dsimp [tip] at less;omega
      have hr : wr a b∈U.val := on (mem_walls.mpr (.inr ⟨hb,rfl⟩))
      have no := U.prop.2.1 _ hj _ hr
      simp only [Crosses,Fin.lt_def,wr,tip,last,Fin.val_zero] at no less
      omega
  · intro ht w hw
    rcases mem_walls.mp hw with ⟨ha,rfl⟩|⟨hb,rfl⟩
    · exact ht.2.2.1.resolve_left (by dsimp [tip];omega)
    · exact (tip_right (last:=last a b) ht rfl).resolve_left (by dsimp [tip,last];omega)

theorem joined_raw (a b : ℕ) (A : Tri (a+2)) (B : Tri (b+2)) :
    raw (((frame a b).equiv (A,B)).val)=raw A+b := by
  let p := fun e : Diag (a+b+3) => e.1.val≠0
  have eq := (frame a b).filter_card A B p
  have wpart : ((walls a b).filter p).card=(if b=0 then 0 else 1) := by
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [walls,ha,hb,p,wl,wr,tip,filter_singleton,filter_insert]
  have rpart : (B.val.filter (p∘lift (secondEmb a b)))=B.val := by
    apply filter_true_of_mem
    intro e _
    change a+1+e.1.val≠0
    omega
  change (((frame a b).joined A B).filter p).card=raw A+b
  rw [eq]
  change ((walls a b).filter p).card + raw A + (B.val.filter (p∘lift (secondEmb a b))).card = _
  rw [wpart,rpart,size_tri (by omega)]
  split <;> omega

noncomputable def rightIndex {m : ℕ} (U : Tri (m+3)) : Fin (m+1) :=
  let t := Classical.choose (tip_exists (n:=m+3) (by omega) U)
  ⟨m+1-t.val,by have h := (Classical.choose_spec (tip_exists (n:=m+3) (by omega) U)).1;dsimp [t];omega⟩

theorem index_eq {a b : ℕ} (U : Tri (a+b+3)) :
    (rightIndex U).val=b ↔ Tip U (tip a b) := by
  let T := Classical.choose (tip_exists (n:=a+b+3) (by omega) U)
  have ht : Tip U T := Classical.choose_spec (tip_exists (n:=a+b+3) (by omega) U)
  change a+b+1-T.val=b ↔ _
  have hi := ht.2.1
  constructor
  · intro eq
    have id : T=tip a b := Fin.ext (by change T.val=a+1;omega)
    exact id ▸ ht
  · intro h
    have eq := congrArg Fin.val (tip_unique ht h)
    change T.val=a+1 at eq
    omega

noncomputable def piecesEquiv (a b : ℕ) : (Tri (a+2) × Tri (b+2)) ≃
    {U : Tri (a+b+3) // (rightIndex U).val=b} := (frame a b).equiv.trans
      (Equiv.subtypeEquivRight (fun U => (has_walls U).trans (index_eq U).symm))

theorem pieces_raw (a b : ℕ) (P : Tri (a+2) × Tri (b+2)) :
    raw ((piecesEquiv a b P).val)=raw P.1+b := joined_raw a b P.1 P.2

end AssocEnum.Root
#print axioms AssocEnum.Root.pieces_raw
