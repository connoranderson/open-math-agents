# A 69-point candidate at length 117 needs at least three unpaired points

Let A be a five-term-progression-free subset of [1,117] with 69 points. Reflect x to 118−x. If A omits 59, at least three of its points lack a partner in A. If it contains 59, at least eight lack partners by the independently certified 61-point maximum for symmetric sets with center.

For the first assertion, the number of unpaired points is odd. If there were only one such point, the remaining 68 would form a symmetric set without the center. Reflect the whole set so the unpaired point z is in [1,58]. The base CNF specifies all possible 68-point symmetric cores. A selector for z forbids its orbit in the core. For each progression through z another clause forbids its four other points from lying in the core whenever z is selected. Requiring at least one selector encodes precisely the existence of an extension. The other direction follows by choosing any true selector, since each selector separately represents a valid extension.

The resulting formula is unsatisfiable. The independent Lean standard-library LRAT checker returned true with 8,237 initial clauses and 2,738,985 proof steps. The following commands reproduce the certificate in this directory, using Python 3, CaDiCaL from Lean 4.33.1 and Lean 4.33.1. CaDiCaL returns exit code 20 for this unsatisfiable problem.

```sh
python3 orbits.py 5 117 68 300
python3 singleton.py 5 117 69 900 emit
cadical -q --lrat singleton-5-117-69.cnf singleton-5-117-69.binary
lean --run VerifyLRAT.lean singleton-5-117-69.cnf singleton-5-117-69.binary
```

The restriction describes the form of any 69-point set. The existence of an unrestricted 69-point set at this length remains open in this calculation.
