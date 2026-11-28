import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat Std.Tactic.BVDecide
def readFormula (p : System.FilePath) : IO (CNF Nat) := do
  let lines := (← IO.FS.readFile p).splitOn "\n"
  let mut clauses := #[]
  let mut expected : Option Nat := none
  for l in lines do
    if l.startsWith "p cnf " then
      expected := (l.splitOn " ").getLast?.bind String.toNat?
    else if !l.isEmpty && !l.startsWith "c" then
      let vals := (l.splitOn " ").filter (!·.isEmpty)
      unless vals.getLast? == some "0" do throw (IO.userError "missing terminator")
      let mut c := []
      for v in vals.dropLast do
        let some x := v.toInt? | throw (IO.userError "bad literal")
        if x == 0 then throw (IO.userError "unexpected internal zero")
        c := (x.natAbs-1, decide (0<x)) :: c
      clauses := clauses.push c.reverse
  unless expected == some clauses.size do throw (IO.userError "incorrect clause count")
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  let [formula, cert] := args | throw (IO.userError "formula.cnf proof.lrat")
  let cnf ← readFormula formula
  let trace ← LRAT.loadLRATProof cert
  let ok := LRAT.check trace cnf
  IO.println s!"LRAT.check = {ok} ({cnf.clauses.size} clauses, {trace.size} proof steps)"
  return if ok then 0 else 1
