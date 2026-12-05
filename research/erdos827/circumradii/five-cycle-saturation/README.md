# Four opposite-site witnesses on a monochromatic five-cycle

Fix an apex A in a planar point set with no three collinear and no four concyclic. For a positive radius r, join sites X and Y when triangle AXY has circumradius r. Suppose five vertices B₀,…,B₄ form a cycle in this graph, with indices modulo 5. Call a quartet poor if two of the four triangles on it have the same circumradius. Then **at most four of the five quartets {A,Bᵢ,Bᵢ₊₁,Bᵢ₊₃} are poor**. A six-point example attains four.

For the 57-site counting argument, a qualifying incidence on edge BᵢBᵢ₊₁ requires every other vertex of its component to extend triangle ABᵢBᵢ₊₁ to a poor quartet. In particular its opposite vertex Bᵢ₊₃ must do so. Every five-cycle therefore loses at least one candidate incidence.

## The four alternatives

Translate, rotate and scale the complex plane to put A at 0, r at 1 and the first circumcenter at z₀=1. Write zᵢ for the circumcenter of ABᵢBᵢ₊₁. Each zᵢ is a unit complex number. The five centers are pairwise distinct, since a shared center would put A and at least three other sites on one circle. Two adjacent unit circles have 0 and Bᵢ as their distinct intersection points. Reflection in the line through the centers interchanges these intersections, so Bᵢ=zᵢ₋₁+zᵢ. Equivalently, their two intersection points have midpoint (zᵢ₋₁+zᵢ)/2.

Fix i and abbreviate the five successive centers zᵢ₋₁,zᵢ,zᵢ₊₁,zᵢ₊₂,zᵢ₊₃ by u,v,w,s,t. Put M=u+v, N=v+w, L=s+t and P=uv, Q=vw, K=st. The quartet under consideration has sites 0,M,N,L. Any two triangles on it share a chord. Neither 0M nor 0N can be that chord. The completed triangle would have radius one and give M or N a third neighbor in its radius graph. The perpendicular bisector of a fixed chord meets the circle of radius one around its endpoint in at most two possible centers, and general position allows only one completing site on each circle.

The remaining choices of common chord give the polynomial equations below.

| Digit | Common chord | Necessary polynomial, equal to zero |
|---|---|---|
| 0 | MN | (L−u−v−w)(Luvw−(uv+uw+vw)K)−uvwK |
| 1 | 0L | K(PN+QM−K(M+N))+L(K²−PQ) |
| 2 | ML | K(u²+K)N−(u²Q+K²)L |
| 3 | NL | K(w²+K)M−(w²P+K²)L |

For digit 0, the other center of a unit circle through M and N is M+N−v=u+v+w. A fourth site on the original circle is forbidden. Expanding |L−u−v−w|²=1 using the unit-center conjugates gives the first row.

For the remaining digits write η(X,Y)=(X−Y)/(conj X−conj Y). Equal circumradii for triangles on a shared chord XY with completing vertices C,D imply η(X,C)η(X,D)=η(Y,C)η(Y,D). Indeed, the sine rule gives equal absolute sines for the two inscribed angles. Equal directed angles modulo π would put all four sites on a circle, so the two directed angles must be negatives of each other modulo π. Doubling their arguments gives the displayed identity.

Here η(0,M)=P, η(0,N)=Q, η(0,L)=K and η(M,N)=−uw. For digit 1 the identity gives (PL−KM)(QL−KN)=K²(L−M)(L−N). Expanding and dividing by the nonzero L gives row 1. For digit 2 the identity gives −u²Q(QL−KN)=K²Q(L−N), giving row 2. Interchanging u,w and M,N gives row 3.

## The rational certificate

If all five quartets were poor, each edge would choose one of the four digits. Cyclic relabeling rotates the digit word. Reversing the cycle reverses that word up to rotation and swaps digits 2 and 3. The verifier enumerates all 1,024 words and checks exactly one representative of each of the 120 orbits. Each representative gives five polynomial equations with integer coefficients in z₁,z₂,z₃,z₄.

The following quantities cannot vanish in a realization.

- The differences of distinct centers, the nonzero centers themselves, and all site coordinates Bᵢ.
- The differences zᵢ₋₁zᵢ−zⱼ₋₁zⱼ for j=i+2. These are differences of the edge directions η(0,Bᵢ) and η(0,Bⱼ). Equality would make 0,Bᵢ,Bⱼ collinear.
- For each quartet of the five sites Bᵢ, the numerator of its cross-ratio minus its complex conjugate, with conjugates substituted from conj Bᵢ=Bᵢ/(zᵢ₋₁zᵢ). The numerator is nonzero by the absence of collinear triples and concyclic quartets.

For a given word let I be the row of the five original polynomials. Singular produces a polynomial matrix T and a row G of polynomials. The verifier explicitly checks G=IT in the four-variable rational polynomial ring. Starting with the polynomial 1, it multiplies the current remainder by one of the nonvanishing quantities. For each resulting dividend D it verifies a polynomial identity D=GQ+R with an exact quotient column Q and remainder R. At a common zero of I this implies D=R. The final remainder is the zero polynomial, so a product of nonvanishing quantities would have to vanish. These identities certify the contradiction without needing the computed basis to be a Gröbner basis.

## Reproduction and sharpness

Run `python3 verify.py` with Singular on the executable path. Alternatively pass `--singular /absolute/path/to/Singular`. The reference replay uses Singular 4.4.1 and ordinary rational arithmetic.

Run `python3 four_witnesses.py` to verify the matching example with standard-library exact integer and rational arithmetic. It parametrizes the four free unit centers as (1−t²+2it)/(1+t²). On four tangent-half-angle boxes, a rational preconditioner and an outward-rounded interval Jacobian give a contraction mapping the product box strictly into itself. Its fixed point enforces four opposite-site collisions simultaneously. The script checks that the Jacobian preconditioner comes from an invertible matrix, all general-position determinants are nonzero throughout the box, and the four triangles in the fifth quartet have distinct radii. The first three collisions use chord BᵢBᵢ₊₃ for i=0,1,2. The fourth uses chord AB₁ for i=3. The five adjacent links have unit circumradius by construction, and the script excludes that radius on every other apex triangle.
