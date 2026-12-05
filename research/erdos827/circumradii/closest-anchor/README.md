# A twelve-point example with a unique closest pair

Twelve points on the hyperbola $xy=1$ have the following properties.

* No three are collinear and no four are concyclic.
* The unique closest pair is $A=(-1,-1)$ and $B=(1,1)$. Five of the other points lie on each side of the line $AB$.
* Every five-point subset contains two triangles with the same circumradius.
* The five points $u$ above the line have pairwise distinct circumradii $R(ABu)$. Every two of them satisfy $R(Auv)=R(Buv)$.

The theorem `ClosestPasch.closest_pair_example` proves all four properties of the **same** configuration. Oskar Freye's closest-pair reduction anticipates five same-side witnesses on a rectangular hyperbola inside a larger point set. The twelve-site example shows that even with a unique closest pair these local witnesses do not force a rainbow five. The reduction's full hypothesis involves 37 points, including 18 on one side. [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/194865) · [Lean endpoint](ClosestAnchoredFaces.lean)

## The coordinates

Write $P(t)=(t,1/t)$. For each of six squared parameters $x_i$, take both $P(\sqrt{x_i})$ and $P(-\sqrt{x_i})$. Put $h(x)=x+1/x$. Four times the squared circumradius of a triangle on three distinct hyperbola sites with squared parameters $a,b,c$ is

$$F(a,b,c)=h(abc)+h(a)+h(b)+h(c).$$

The six parameters, in order from index 0 to 5, are $1,1/16,u,v,1/64,1/w$. Set $K=1132625/1024=F(1,1/16,1/64)$. We arrange four equal values of $F$ on the index triples $014,025,135,234$. For $846.1\le w\le846.2$, let $u$ and $v$ be the larger roots $y$ of the following quadratic, taking $m=1$ and $m=16$ respectively.

$$(1+mw)y^2-\big[(Km-m^2-1)w-m(w^2+1)\big]y+mw(1+mw)=0.$$

This sets $F(1/m,y,1/w)=K$. Rational inequalities keep $254<u<255$ and $158<v<159$ throughout the interval. At the endpoints, $F(u,v,1/64)-K$ has opposite signs. Continuity supplies a common choice of $w$. The proof uses real roots and exact rational inequalities. [Parameter existence](ClosestPaschRoots.lean)

A line intersects this hyperbola in at most two points. Four distinct sites can lie on a common circle only if the product of their signed parameters is 1. The coordinate intervals exclude this for every four-site choice. The anchors have squared distance 8. All other pairs differ by at least 3 in some coordinate. The intervals also determine both half-plane counts. [Rational intervals and separation](ClosestPaschBoxes.lean) · [Geometric theorem](ClosestPaschTwelve.lean)

If a five-set contains an antipodal pair, two triangles obtained by exchanging those two sites have the same squared-parameter triple. Otherwise its five indices contain two of the four marked triples. In both cases there are two triangles of equal circumradius. For the last one-sided condition, triangles $Auv$ and $Buv$ have the same squared parameters, while $4R(ABu)^2=2h(x_i)+4$ takes different values at the five indices above the line. [One-sided conditions](ClosestAnchoredFaces.lean) · [Earlier twelve-point construction](../TwelveProof.md)

## Replay

From this directory in the signed research checkout, run the following using a built Formal Conjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 ReplayAnchor.py /path/to/formal-conjectures
```

The script checks the hashes, replays the exact interval and five-set checks, and rebuilds the Lean dependency closure in an empty temporary directory. Seven declarations are audited for their axioms. The accepted axioms are propositional extensionality, classical choice, and quotient soundness.
