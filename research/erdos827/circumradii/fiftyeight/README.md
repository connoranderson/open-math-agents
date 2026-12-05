# Every 58 points in general position contain a rainbow five

For 58 planar points with no three collinear and no four concyclic, at least 5,746 five-point subsets have ten distinct triangle circumradii. The lower counts rise to 121,765 at 59 points and 180,894 at 60. An explicit formula applies to every set size from 19 upward. [Counting argument](FiftyEightCount.md) · [Lean theorems](FiftyEightFull.lean)

The new ingredient discards every poor extension of a marked triangle before counting partners in a fixed-radius graph of maximum degree two. It combines with MacChan1203's shadow argument, Mason Chambers's bounded-degree estimate, and the previously checked nine-point expansion. The accompanying shorter existence proof gives a direct argument for the equality case. [Existence proof](FiftyEightProof.md) · [Charging lemma](UncoveredCharge.lean)

## Replay

Use the checkout of this signed branch, which contains the prior proof sources one directory above this folder. From this folder, run the following with a Mathlib-built formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 Replay58.py /path/to/formal-conjectures
```

The script checks the pinned Lean and Mathlib revisions, verifies the source hashes, and rebuilds the transitive proof dependencies in an empty temporary directory. Seven declarations in the new modules are audited. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.
