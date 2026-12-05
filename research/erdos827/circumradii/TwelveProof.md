# Twelve general-position points can all miss a rainbow five

Take the six squared parameters below and use both signs of their square roots. The resulting twelve points (s,1/s) lie on the rectangular hyperbola. Every five of them contain two triangles with the same circumradius. The construction proves the lower bound $n_5\ge13$ for the general-position problem in the Euclidean plane. [Lean theorem](TwelveObstruction.lean)

| Index | Squared parameter | Range |
|---|---|---|
| 0 | 1/3 | exact |
| 1 | 1/4 | exact |
| 2 | u | 12 < u < 13 |
| 3 | v | 15 < v < 16 |
| 4 | 1/5 | exact |
| 5 | t | 10.8 < t < 10.9 |

## Four triples with the same radius

Four times the squared circumradius of a triangle with squared parameters x,y,z is

    F(x,y,z) = h(xyz)+h(x)+h(y)+h(z),    h(x)=x+1/x.

Choose the parameters so that the triangles on index triples 014, 025, 135 and 234 have the same value of F, namely 364/5. Each index occurs in exactly two of these four triples. Omitting any one of the six indices therefore leaves two intact triples with the same radius. This covers every five-set with distinct squared parameters. If two points of a five-set have the same square, combining either point with the same two other vertices gives distinct triangles with equal F. [Finite selection argument](PaschRepeat.lean) · [Geometric transfer](PaschLower.lean)

## Finding the six parameters exactly

The first triple satisfies F(1/3,1/4,1/5)=364/5. With m=3 or m=4 and t positive, the equation F(1/m,y,t)=364/5 becomes the quadratic equation $Ay^2-By+C=0$, where

    A = t(t+m)
    B = (364m/5−m²−1)t−mt²−m
    C = m(t+m).

Let u(t) be the larger root for m=3, and v(t) the larger root for m=4. Throughout [10.8,10.9] the first root lies between 12 and 13 and the second lies between 15 and 16. Lean bounds each larger root by evaluating its quadratic at the proposed endpoints and checking the upper endpoint lies to the right of the vertex. It also checks that both roots are continuous on the interval.

The fourth equation F(u,v,1/5)=364/5 is equivalent to

    (uv+5u+5v+26−364)uv +5u+5v+25 = 0.

At t=10.8 the quadratic tests give u>12.7 and v>15.55, so the left side is positive. At t=10.9 they give u<12.6 and v<15.45, so it is negative. The intermediate value theorem gives an interior t that satisfies all four equations. This establishes existence using rational inequalities and a continuous function. [Root bounds and intermediate value argument](PaschRoots.lean) · [Six-parameter theorem](PaschExample.lean)

## General position

A line meets the hyperbola in at most two points. Four distinct parameters on a circle must have signed product one, as follows by substituting (s,1/s) in the circle equation. Their squared parameters would then have product one as well.

The small squared parameters lie between 1/5 and 1/3 and the three large ones lie between 10 and 16. A product of four with at most one large factor is less than one, since 16/27<1. A product with at least two large factors exceeds one, since $10^2/5^2>1$. This also covers repetitions. Thus no four of the twelve points are concyclic. [General-position proof](PaschParameters.lean)
