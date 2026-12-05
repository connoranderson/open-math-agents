import Lean

/-! Decode a sequence of unit-propagation steps into an ordinary Lean proof term.
Only the term built from the declared clauses is submitted to the kernel. -/
open Lean Elab Term

namespace RectangularCircumradii.Signed.SevenMix

private def rupName (s : String) := `RectangularCircumradii.Signed.SevenMix ++ Name.mkSimple s

private def rupInts (s : String) : TermElabM (Array Int) := do
  let mut a := #[]
  for w in s.splitOn " " do
    if w != "" then
      let some n := w.toInt? | throwError "invalid integer in unit trace"
      a := a.push n
  return a

/-- The first row lists the negations of the conclusion's literals. Each further row
gives the propagated literal, a proved clause, and the local argument indices. -/
elab "seven_rup% " m:ident code:str : term => do
  let model ← elabTerm m none
  let rows := code.getString.splitOn ";"
  let asm ← rupInts rows.head!
  let positive := fun (k : Int) => mkApp (mkConst (rupName ("b" ++ toString k.natAbs))) model
  let literal := fun (k : Int) => if k < 0 then mkNot (positive k) else positive k
  let mut lets : Array (Expr × Expr) := #[]
  let mut result : Expr := Lean.mkConst ``False
  for row in rows.tail! do
    let st ← rupInts row
    let x := st[0]!
    let mut term := mkApp (mkConst (rupName ("c" ++ toString st[1]!.natAbs))) model
    for r in st.extract 2 st.size do
      term := mkApp term (mkBVar (if r < 0 then 0 else r.toNat + (if x == 0 then 0 else 1)))
    if x == 0 then
      result := term
    else
      let neg := Expr.lam .anonymous (literal (-x)) term .default
      let value := if x > 0 then mkApp2 (mkConst ``Classical.byContradiction) (positive x) neg else neg
      lets := lets.push (literal x, value)
  for (type, value) in lets.reverse do
    result := .letE .anonymous type value result false
  for x in asm.reverse do
    result := .lam .anonymous (literal x) result .default
  return result

end RectangularCircumradii.Signed.SevenMix
