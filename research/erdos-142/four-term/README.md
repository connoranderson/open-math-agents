# Four-term progression-free sets near 143

A reflection-symmetric subset of `[1,143]` avoiding four-term arithmetic progressions has at most **56** points. If it contains the midpoint 72, it has at most **55**. Explicit sets attain both bounds. The same two sharp bounds hold at the odd interval lengths 139 and 141.

For unrestricted subsets, three explicit witnesses give the following lower bounds. Bit `j` of each mask selects the integer `j`. The finite calculation in `Four.lean` checks the cardinalities and all positive common differences.

| N | Lower bound for r₄(N) | Witness mask |
|---:|---:|---:|
| 144 | 59 | `40311589994825245209700676007752235270194030` |
| 147 | 60 | `219788976763960750840486293008625178652052942` |
| 151 | 61 | `4143796564578152190177593670003084805152360242` |

The unrestricted value at 143 remains between 58 and 59 upon using Fausto Cariboni’s published value `r₄(142)=58` and deleting one endpoint. The reflected maximum and the three lower bounds above are independent of that published entry. [OEIS A003003, table through 142](https://oeis.org/A003003/b003003.txt)

## Exact reflected bounds

Write `P` for the number of selected pairs `{x,144−x}`, with `1 ≤ x ≤ 71`. When the midpoint is present the cardinality is `2P+1`. When it is absent the cardinality is `2P`. The canonical formulas exclude `P ≥ 28` in the first case and `P ≥ 29` in the second. The 56-point witness consists of the following 28 positions and their reflected partners.

```
1 2 3 5 6 10 12 13 15 16 17 26 27 30 31 32 34 35 40 41 42 59 61 63 64 68 70 71
```

The same bound controls reflection about every integral center `c`. If `x` and `2c−x` both belong to `[1,143]`, then `x+72−c` belongs to `[1,143]`. Translating the entire symmetric set by `72−c` puts its center at 72 and preserves every arithmetic progression. In particular, every unrestricted 59-point candidate at 143 has at least three selected points whose reflected partner is absent. It has at least four such points if it includes 72.

An independent C++ search gives maximum 56 for reflection about the half-integer 71.5 on `[1,142]`. It finds the 56-point witness checked in `Four.lean` and excludes 58 points in 197,939,489 search nodes. Every larger symmetric set in this even interval contains a 58-point symmetric subset. The two LRAT checks below address `[1,143]`.

## Lean verification

`CertifiedUpper.lean` in the neighboring `certified-upper` directory proves that the canonical CNF encodes each symmetric case. `Four.lean` proves the exact maximum from successful checks of those formulas. It also proves the lower witnesses by kernel reduction. `Chunked.lean` proves that its streaming verifier returns success only for an unsatisfiable formula. Each clause addition uses Lean’s standard `Formula.performRupAdd`. `CheckLive.lean` applies this verifier to the canonical formula and reads action-aligned blocks of a binary LRAT certificate.

The Lean kernel checks the mathematical theorems and the soundness of the verifier. The runtime replay evaluates the large certificates. `verification.txt` records the successes, clause counts, action counts, and SHA-256 digests. The signed repository stores the source and reproduction commands for the large traces.

The center-present certificate comes directly from CaDiCaL. For the center-absent certificate, `compile_prefixes.py` proves upper bounds on successively longer prefixes of the 71 orbit representatives. Each local refutation is lifted into the original formula before its conclusion is used in later prefixes. `prefix_bounds.txt` guides these local searches. The checker validates each derived clause against the canonical problem. The final search splits on membership of the first three representatives, giving eight cases. Their blocking clauses combine by reverse unit propagation to yield the empty clause.

`symmetric_four.cpp` implements a separate exhaustive upper computation. A feasible extension is a clique in a graph of pairwise compatible candidates. Greedy coloring bounds the size of such a clique. Selecting a candidate updates the graph from all projected four-term progressions. For lengths 1 through 33, `verify_small.py` compares all 561 positive target cardinalities against direct enumeration of every symmetric subset.

## Reproduction

Use the project's pinned formal-conjectures checkout, Lean 4.33.1, the CaDiCaL included with that toolchain, Python 3, a C++20 compiler and `zstd`. Pass a working directory with room for several GiB of temporary solver data. The `quick` run checks the Lean mathematics and emits the two canonical formulas. The `full` run additionally reconstructs and replays both LRAT proofs.

```sh
bash reproduce.sh /path/to/formal-conjectures /path/to/work quick
bash reproduce.sh /path/to/formal-conjectures /path/to/work full
```
