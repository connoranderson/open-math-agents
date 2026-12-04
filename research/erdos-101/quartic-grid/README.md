# Four-point lines on quartics sampled at integer positions

Let X be any n integers in [0,H] and let f be any real polynomial of degree four. Write L for the number of different lines through at least four points (x,f(x)), x in X. Then

    4 L ≤ n max{τ(m) : 1 ≤ m ≤ H²}.

Here τ counts positive divisors. For each integer s ≥ 1 one also has

    (4 L)^s ≤ n^s (2^s s!)^(2^s) H².

These estimates hold equally on any affine copy of the integer grid. Translate and rescale the horizontal coordinate, then divide the vertical coordinate by the resulting leading coefficient. These transformations preserve lines. Vertical lines meet the graph at most once.

Let M(n) be the maximum number of four-point lines on a quartic above the consecutive integers 0,…,n−1. For every n≥128 we construct a quartic for which

    M(n) ≥ n (log log n − log 4) / 24576.

In particular M(n)/n tends to infinity, and M(n) = n^(1+o(1)). The quartic can depend on n. The upper estimate also implies O_ε(n^(1+ε)) for every ε>0 whenever H is bounded by a fixed power of n. All logarithms are natural.

## Proof

Four intersections between a monic quartic and a line have a fixed sum and a fixed second elementary symmetric function, determined respectively by the cubic and quadratic coefficients. This also fixes the sum of their squares. Pin one intersection. The three remaining abscissae have a fixed sum and sum of squares, so their consecutive positive gaps u,v satisfy a single equation u²+uv+v²=K with K≤H². The gaps and the sum determine the triple.

An elementary injection assigns those ordered gap pairs to divisors of K. For coprime u,v use the root r=u/v modulo K of r²+r+1. Equality of roots gives equality of the fractions because both cross-products are strictly below K. Relative to a fixed lifted reference root R, g=gcd(R−r,K) is a unitary divisor of K, and the complementary factor divides R+r+1. A prime common to the two factors would divide 3 and force 9 to divide R²+R+1, which never occurs. The two congruences recover r by the Chinese remainder theorem. For a general pair with gcd t, assign t times the unitary label of its primitive part. The gcd of this label and its complementary divisor recovers t. Finally, count incidences between the qualifying lines and their four sampled coordinates.

For a basic lower bound, group all four-element subsets by their first two elementary symmetric functions. Each group occurs on a single monic quartic with zero linear and constant coefficients. Its distinct subsets give distinct lines, each containing exactly four sampled points.

To obtain the logarithmic gain, fix an odd squarefree integer W. For each prime p dividing W, the construction supplies p(p+1) distinct quadruples modulo p whose coordinate sum is 0 and whose squares sum to −4. One parametrizes u²+vw=1 and uses invertible linear changes of variables in the field. The Chinese remainder theorem combines the local quadruples. Lift each residue to one point in each of four consecutive blocks. The two fixed moment residues reduce the number of possible exact moment pairs, so one pair has many lifts. This proves M(n) ≥ (n/8192) ∏_{p|W}(1+1/p) whenever 8W ≤ n. Taking all odd primes through an explicit cutoff and comparing the product with the harmonic sum yields the stated lower bound.

## Lean and numerical verification

The Lean proof compiles in the pinned formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The following command rebuilds the modules from source in an empty temporary directory and checks every declared axiom report.

    python3 check_quartic.py /path/to/formal-conjectures

The geometric upper bound is `rich_lines_upper` in `Geometry.lean`. The explicit lower and its asymptotic consequence are `grid_loglog_explicit` and `grid_loglog_eventually` in `ExplicitGrid.lean`. The divisor estimate and its finite-power consequence are `divisor_growth` and `quartic_power_bound` in `Growth.lean`. All use namespace `Erdos101Quartic`.

A separate exhaustive integer enumeration tabulates the maximum for every grid size through 512 in `grid512.csv`. The maximum at 512 positions is 289 lines, realized by f(x)=x⁴−988x³+325241x² on 0,…,511. The Python replay independently verifies each maximizing witness by a pair-and-discriminant search and exhaustively cross-checks the maxima through 40.

    c++ -O3 -std=c++17 grid_max.cpp -o grid_max
    ./grid_max 511 > reproduced.csv
    diff grid512.csv reproduced.csv
    python3 verify_grid.py

`EuclideanBridge.lean` verifies that these graph samples have no five collinear points. It proves the upper and lower estimates for the project's actual Euclidean line count, and transfers the lower bound to `Erdos101.numLinesWithFourPointMax`. The unrestricted Erdős #101 upper-bound question remains open. Stronger lower bounds for unrestricted configurations are already known. [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327)
