import CertifiedUpper
import Chunked
import Std.Tactic.BVDecide.LRAT.Parser

open Std Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.LRAT.Internal Erdos142Upper Erdos142Chunk

private partial def readN (s : IO.FS.Stream) (n : Nat) (a := ByteArray.empty) : IO ByteArray := do
  if a.size == n then return a
  let b ← s.read (n-a.size).toUSize
  if b.isEmpty then throw (IO.userError "incomplete input stream")
  readN s n (a++b)

private partial def consume (stream : IO.FS.Stream) (state : State n) (count blocks : Nat) : IO UInt32 := do
  let b ← readN stream 4
  let len := b[0]!.toNat + 256*b[1]!.toNat + 65536*b[2]!.toNat + 16777216*b[3]!.toNat
  if len == 0 then
    unless (← stream.read 1).isEmpty do throw (IO.userError "frame data after terminator")
    IO.println s!"RUP chunk check={accepted state}, {count} actions, {blocks} blocks"
    return if accepted state then 0 else 1
  let data ← readN stream len
  let .ok actions := LRAT.parseLRATProof data | throw (IO.userError s!"parse failure at frame {blocks}")
  let state' := push state actions
  match state' with
  | .failure => throw (IO.userError s!"verified RUP action failed in frame {blocks}")
  | _ => pure ()
  let total := count+actions.size
  if (blocks+1)%128==0 then
    IO.println s!"verified {blocks+1} blocks / {total} actions"
    (← IO.getStdout).flush
  consume stream state' total (blocks+1)

def main (args : List String) : IO UInt32 := do
  let [mode, ns, ks, ts] := args | throw (IO.userError "mode N k threshold")
  let some n := ns.toNat? | throw (IO.userError "invalid N")
  let some k := ks.toNat? | throw (IO.userError "invalid k")
  let some t := ts.toNat? | throw (IO.userError "invalid threshold")
  let cnf ← match mode with
    | "plain" => pure (formula n k t id [])
    | "center-in" => pure (groupedFormula n k t [(n/2+1,true)])
    | "center-out" => pure (groupedFormula n k t [(n/2+1,false)])
    | _ => throw (IO.userError "invalid formula mode")
  IO.println s!"{mode}: N={n} k={k} threshold={t}, {cnf.clauses.size} canonical clauses"
  (← IO.getStdout).flush
  consume (← IO.getStdin) (.more (CNF.convertLRAT cnf)) 0 0
