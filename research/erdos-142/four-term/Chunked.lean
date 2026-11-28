import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Internal.LRATCheckerSound

namespace Erdos142Chunk
open Std Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

/-- An LRAT proof may be read in chunks while retaining the verified formula. -/
inductive State (n : Nat) where
  | more (f : DefaultFormula n)
  | success
  | failure

def checkPart (f : DefaultFormula n) (proof : Array IntAction) (idx : Nat) : State n :=
  if h : idx < proof.size then
    match intActionToDefaultClauseAction n proof[idx] with
    | none => checkPart f proof (idx+1)
    | some (.addEmpty _ hints) =>
      if (Formula.performRupAdd f Clause.empty hints).2 then .success else .failure
    | some (.addRup _ c hints) =>
      let (f', ok) := Formula.performRupAdd f c hints
      if ok then checkPart f' proof (idx+1) else .failure
    | some (.addRat ..) => .failure
    | some (.del ids) => checkPart (Formula.delete f ids) proof (idx+1)
  else .more f

def State.SoundFor (p : PosFin n → Bool) : State n → Prop
  | .more f => Formula.ReadyForRupAdd f ∧ (p ⊨ f)
  | .success => False
  | .failure => True

theorem part_sound {p : PosFin n → Bool} (f : DefaultFormula n) (proof : Array IntAction)
    (idx : Nat) (hr : Formula.ReadyForRupAdd f) (hp : p ⊨ f) :
    (checkPart f proof idx).SoundFor p := by
  fun_induction checkPart
  case case1 ih => exact ih hr hp
  case case2 => exact (addEmptyCaseSound _ hr _ (by assumption)) p hp
  case case3 => trivial
  case case4 ih => apply ih <;> grind [Liff]
  case case5 => trivial
  case case6 => trivial
  case case7 ih => exact ih (by grind) (Formula.limplies_delete p hp)
  case case8 => exact ⟨hr,hp⟩

def push (s : State n) (chunk : Array IntAction) : State n :=
  match s with
  | .more f => checkPart f chunk 0
  | .success => .success
  | .failure => .failure

theorem push_sound {s : State n} {p : PosFin n → Bool} (hs : s.SoundFor p)
    (chunk : Array IntAction) : (push s chunk).SoundFor p := by
  cases s with
  | more f => exact part_sound f chunk 0 hs.1 hs.2
  | success => exact hs
  | failure => trivial

def accepted (s : State n) : Bool := match s with | .success => true | _ => false

theorem chunks_sound (cnf : CNF Nat) (chunks : List (Array IntAction))
    (h : accepted (chunks.foldl push (.more (CNF.convertLRAT cnf)))) : cnf.Unsat := by
  apply CNF.unsat_of_convertLRAT_unsat
  intro p hp
  have initial : (State.more (CNF.convertLRAT cnf)).SoundFor p :=
    ⟨CNF.convertLRAT_readyForRupAdd cnf, hp⟩
  have preserved (xs : List (Array IntAction)) (s : State _) (hs : s.SoundFor p) :
      (xs.foldl push s).SoundFor p := by
    induction xs generalizing s with
    | nil => exact hs
    | cons a as ih => exact ih _ (push_sound hs a)
  have result := preserved chunks _ initial
  generalize chunks.foldl push (.more (CNF.convertLRAT cnf)) = s at h result
  cases s <;> simp_all [accepted,State.SoundFor]

end Erdos142Chunk
#print axioms Erdos142Chunk.chunks_sound
