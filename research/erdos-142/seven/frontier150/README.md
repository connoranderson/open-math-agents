# Exact seven-term values starting at 150

The largest subset of [1,150] with no seven distinct terms in arithmetic progression has **111 points**. The upper bound uses the published smaller interval bounds and an exhaustive SAT search. The archive includes the original blocking cores, a second CNF generator, an independent SAT replay of every core, and a separate exhaustive enumeration of the cases. The matching 111-point set and 30 further interval witnesses are checked in Lean. The SAT upper bound has not been converted into a Lean kernel proof.

The smaller bounds in shao.dat through 148 come from Shao, Deng, Liang and Xu’s Table 4, interpolating with monotonicity and the fact that the maximum can rise by at most one per step. The entry 149 ≤ 111 follows from their final entry 148 ≤ 110. The bounds through 94 also agree with the earlier independent enumeration in this archive. Table 4 had already corrected the relevant errors in Rubin's 1973 table. These computations extend that published table. Priority with respect to other work remains unconfirmed. [Shao et al. (2012)](https://doi.org/10.1016/j.jcss.2011.09.003) · [Original Table 4](https://figures.semanticscholar.org/a568323e8a8289248744af71ac5887dff58679b9/6-Table4-1.png) · [Rubin, Table I](https://oeis.org/A003002/a003002.pdf)

## The finite exclusion

Suppose 112 elements could be selected. Splitting [1,150] into three consecutive intervals of length 50 gives at least 38 elements in one interval. Its selected elements contain a seven-term-free set of exactly 38 points. Reflection interchanges the outer intervals. Moreover, all of positions 1, 2 and 3 have to be occupied, because at most 109 selected points fit into [4,150]. A 38-subset of the first interval can therefore be chosen to contain those three points.

An initial depth-first enumeration found 104,607 seven-term-free 38-subsets of [1,50]. An independent hitting-set enumeration generated the same masks from scratch, using only the progression edges. It branches on the first missing point of an unhit progression. Each branch is disjoint from its siblings, and any packing of more disjoint unhit progressions than the remaining hole budget rules out that branch.

CaDiCaL195 excluded 78,713 positive assumption cores for the outer block and 37,587 for the middle block. Each core is a set of points which cannot all be occupied in a global 112-point solution. The independent enumeration audit checks that these cores cover all 86,901 admissible outer masks and all 104,607 middle masks. A core for the middle block can also be reflected across the midpoint of [1,150].

The independent encoder uses point variables and thresholds for the number of selected points in each prefix. It encodes the complete prefix recurrence, the fixed cardinality 112, all seven-term exclusions, and every translated interval bound. MiniSat22 rechecked all 116,300 cores. After an UNSAT answer the negation of that core is retained as a clause. Each retained middle-block clause may also be reflected, since the search problem is invariant under the global reflection. The archived discovery CNF and the independent encoding both describe necessary conditions on the 112-point subset.

## The other exact entries

Each line of witnesses.tsv gives the interval length N, the exact value, and the decimal bitmask of a witness. Bit i corresponds to i in [1,N]. The witnesses come from affine images of the two-digit modulo-49 construction. For each of the following 30 entries, partitioning [1,N] after position 150 gives the matching upper bound r₇(N) ≤ 111 + r₇(N−150). Within each row the extremal value increases by one at each step.

| N | r₇(N) |
|---|---|
| 150–153 | 111–114 |
| 157–160 | 117–120 |
| 164–167 | 123–126 |
| 171–173 | 129–131 |
| 258 | 192 |
| 262–265 | 195–198 |
| 269–272 | 201–204 |
| 276–279 | 207–210 |
| 283–285 | 213–215 |

Endpoint.lean verifies each lower witness and each deduction from the two explicit upper bounds. The latter are hypotheses of the Lean declarations. The r₇(150) upper input is supplied by the independent SAT replays described above.

## Reproduce

Run these commands in a working copy of this directory. The C++ audit uses only compressed masks and the C++ standard library. MiniSat22 is provided by python-sat.

```sh
for f in all50x38.dat cores50-0.dat cores50-50.dat
do
  xz -dc "$f.xz" > "$f"
done
c++ -std=c++17 -O3 audit.cpp -o audit
./audit all50x38.dat cores50-0.dat cores50-50.dat
python3 -m venv venv
venv/bin/pip install python-sat==1.9.dev25
venv/bin/python replay.py . --offset 0
venv/bin/python replay.py . --offset 50
```

The expected terminal lines are in audit.txt and solvers.txt. To generate the independent DIMACS formula, run `python3 encode.py shao.dat`. The discovery encoding is in discovery.cnf.xz. For the formal results compile Seven.lean first in the pinned formal-conjectures environment, put its olean on LEAN_PATH, and then compile Endpoint.lean.
