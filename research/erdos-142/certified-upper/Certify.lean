import CertifiedUpper
import Std.Tactic.BVDecide.LRAT.Parser

open Erdos142Upper Std.Tactic.BVDecide

def main (args : List String) : IO UInt32 := do
  let [cmd,mode,nstr,kstr,tstr,path] := args |
    throw (IO.userError "Arguments: emit|check mode N k threshold file")
  let some n := nstr.toNat? | throw (IO.userError "Expected a natural length")
  let some k := kstr.toNat? | throw (IO.userError "Expected a natural progression length")
  let some t := tstr.toNat? | throw (IO.userError "Expected a natural threshold")
  let f ← match mode with
    | "plain" => pure (formula n k t id [])
    | "pairs" => pure (groupedFormula n k t [])
    | "center-in" => pure (groupedFormula n k t [(n/2+1,true)])
    | "center-out" => pure (groupedFormula n k t [(n/2+1,false)])
    | _ => throw (IO.userError "Expected plain, pairs, center-in or center-out")
  match cmd with
  | "emit" =>
    IO.FS.writeFile path f.dimacs
    return 0
  | "check" =>
    let trace ← LRAT.loadLRATProof path
    let ok := LRAT.check trace f
    IO.println s!"{mode} N={n} k={k} threshold={t}: LRAT.check={ok}, {f.clauses.size} clauses, {trace.size} steps"
    return if ok then 0 else 1
  | _ => throw (IO.userError "Expected emit or check")
