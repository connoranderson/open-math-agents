import CertifiedUpper
import Mathlib.Tactic.Sat.FromLRAT

namespace Erdos142Upper.KernelReplay

def literal (l : Std.Sat.Literal ℕ) : Sat.Literal :=
  if l.2 then .pos l.1 else .neg l.1

def translate (f : Std.Sat.CNF ℕ) : Sat.Fmla :=
  f.clauses.toList.map fun c => c.map literal

private lemma clause_ok (a : ℕ → Bool) (c : Std.Sat.CNF.Clause ℕ)
    (h : c.eval a=true) : Sat.Valuation.satisfies (fun i => a i=true) (c.map literal) := by
  induction c with
  | nil => simp at h
  | cons l c ih =>
    rcases l with ⟨i,p⟩
    intro hneg
    apply ih
    cases p <;> cases he : a i <;>
      simp_all [literal,Sat.Valuation.neg,Std.Sat.CNF.Clause.eval]

theorem derived_unsat (f : Std.Sat.CNF ℕ) (h : (translate f).proof []) : f.Unsat := by
  intro a
  apply Bool.eq_false_iff.mpr
  intro hs
  apply h (fun i => a i=true)
  constructor
  intro c hc
  obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hc
  have hall : f.clauses.toList.all (fun c => c.eval a) = true := by
    simpa [Std.Sat.CNF.eval] using hs
  exact clause_ok a old (List.all_eq_true.mp hall old hold)

open Lean Elab Term

/-- Elaborate an LRAT input as a kernel proof that a given propositional
formula derives the empty clause. Matching the CNF to the stated formula
uses kernel definitional equality. -/
elab "derive_empty " cnf:term:max ppSpace lrat:term:max : term => do
  let cnfText ← unsafe evalTerm String (mkConst ``String) cnf
  let lratText ← unsafe evalTerm String (mkConst ``String) lrat
  let name ← mkAuxName `replay
  let (_,_,_,pr) ← Mathlib.Tactic.Sat.fromLRATAux cnfText lratText name
  return pr

deriving instance DecidableEq for Sat.Literal
instance : DecidableEq Sat.Clause := inferInstanceAs (DecidableEq (List Sat.Literal))

theorem transport {f : Std.Sat.CNF ℕ} {g : Sat.Fmla} (h : g.proof [])
    (he : translate f = g) : f.Unsat := by
  apply derived_unsat
  exact he.symm ▸ h

/-- Name shared proofs of clauses as they are derived, so later kernel terms
can reference those declarations without expanding the earlier derivations. -/
private meta def replaySteps (cnfText lratText : String) (name : Name) : MetaM Expr := do
  let .success _ (_,arr) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,cnfText.startPos⟩ |
    throwError "Cannot parse CNF"
  if arr.isEmpty then throwError "Empty formula"
  let ctxBody := Mathlib.Tactic.Sat.buildConj arr 0 arr.size
  let ctxName ← mkAuxDeclName (name ++ `context)
  addDecl (.defnDecl {
    name := ctxName
    levelParams := []
    type := mkConst ``Sat.Fmla
    value := ctxBody
    hints := .regular 0
    safety := .safe })
  let ctx := Lean.mkConst ctxName
  let hinit := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
  let mut db := (Mathlib.Tactic.Sat.buildClauses arr ctx 0 arr.size ctxBody hinit default).2
  let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_,lratText.startPos⟩ |
    throwError "Cannot parse LRAT"
  for step in steps do
    match step with
    | .del ids => db := ids.foldl (·.erase ·) db
    | .add i ns hints =>
      let cl := Mathlib.Tactic.Sat.buildClause ns
      let .ok body := Mathlib.Tactic.Sat.buildProofStep db ns hints ctx cl |
        throwError "Invalid RUP derivation at clause {i}"
      let nm := Name.num (name ++ `clause) i
      addDecl (.thmDecl {
        name := nm
        levelParams := []
        type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx cl
        value := body })
      let pr := Lean.mkConst nm
      if ns.isEmpty then return pr
      db := db.insert i {lits:=ns,expr:=cl,proof:=pr}
  throwError "Missing empty clause"

elab "derive_by_steps " cnf:term:max ppSpace lrat:term:max : term => do
  let text₁ ← unsafe evalTerm String (mkConst ``String) cnf
  let text₂ ← unsafe evalTerm String (mkConst ``String) lrat
  replaySteps text₁ text₂ (← mkAuxName `replay)

end Erdos142Upper.KernelReplay
