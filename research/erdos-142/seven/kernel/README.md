# Closed kernel proofs at 54 and 55

`Corrections.lean` proves r₇(54)=42 and r₇(55)=43. Neither theorem takes a finite upper bound, a SAT result, or an extra axiom as a hypothesis. The original printed values differ, and the values proved here agree with Shao et al.’s Table 4. [Original Table 4](https://figures.semanticscholar.org/a568323e8a8289248744af71ac5887dff58679b9/6-Table4-1.png)

Suppose 43 of the 54 positions can be retained. The set H of holes has size at most 11 and intersects every seven-term progression. Each node of the certificate decides whether a position is a hole. A leaf either exhibits a progression with no remaining eligible hole, or exhibits more progressions than the remaining hole budget whose eligible hole positions are pairwise disjoint. The latter require distinct holes. `Cover.lean` proves both leaf rules and the branching rule once for every finite hitting problem. `Bridge.lean` proves that the complement of an actual seven-term-progression-free set supplies exactly such a hitting set.

The certificate covers 175,557 search nodes. The generated Lean source separates checks of numerical subtrees from the subsequent applications of the proven branching rule. `Fast54.lean` provides the kernel-checked lookup table for progression masks. The full check of `Upper54.lean` took 88 seconds on the development host. Its SHA-256 is `aa9d7759905d3cacf48af31371d92712c3c2d103ace49a1d20804ca5778c78f0`.

Use Lean 4.33.1 with the project’s pinned Mathlib and formal-conjectures packages on `LEAN_PATH`. Inside the `seven` directory, run

```sh
export LEAN_PATH="$PWD:$PWD/kernel:$LEAN_PATH"
lean -o Seven.olean Seven.lean
lean -o Beyond.olean Beyond.lean
cd kernel
lean -o Cover.olean Cover.lean
lean -o Bridge.olean Bridge.lean
lean -o Fast54.olean Fast54.lean
xz -dc Upper54.lean.xz > Upper54.lean
lean -o Upper54.olean Upper54.lean
lean Corrections.lean
```

The numerical certificate can also be regenerated from scratch with `python3 construct.py 54 43` and `python3 shards.py 54 43 all 256` inside this directory. The first program constructs the tree and the second translates it to Lean. Replacing either program or changing a generated term still requires the Lean kernel to verify the resulting theorem.
