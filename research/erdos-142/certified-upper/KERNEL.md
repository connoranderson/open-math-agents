# Kernel replay of a finite upper bound

`KernelSmall.lean` proves the closed statement `Set.IsAPOfLengthFree.maxCard 3 8 ≤ 4`. Its axiom report contains propext, Classical.choice and Quot.sound. It gives a small reproducible example of taking one of the counting formulas all the way to a closed theorem.

`KernelReplay.lean` translates Lean's Boolean CNF to the formula semantics in Mathlib.Tactic.Sat. The elaborator processes RUP additions and registers each learned clause as a Lean theorem. The final empty clause proves unsatisfiability. Kernel evaluation verifies that the starting formula is equal to the translation of the counting formula from `CertifiedUpper.lean`. A solver or elaborator error cannot furnish the promised conclusion without a term that passes Lean's checker.

In the pinned Lean 4.33.1 formal-conjectures environment, add this directory to LEAN_PATH and compile the following modules in order.

```sh
lean -o CertifiedUpper.olean CertifiedUpper.lean
lean -o KernelReplay.olean KernelReplay.lean
lean KernelSmall.lean
```

The tiny DIMACS input and text LRAT certificate required by the last command are included. Larger finite computations are reported separately in README.md.
