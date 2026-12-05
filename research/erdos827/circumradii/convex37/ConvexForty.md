# Distinct circumradii among 40 points in convex position

**Theorem.** Among the vertices of any strictly convex 40-gon with no four vertices on a circle there are at least 380 five-vertex subsets whose ten triangle circumradii are pairwise distinct.

The earlier bound for this convex problem was 49 in the project's research archive. Two observations improve the count. A reflected circumcenter singles out a unique vertex that can pay for a shared-edge collision. At each apex, the number of those collisions on short chords also limits the sizes of the individual classes of triangles of a common radius. [Earlier convex proof](https://github.com/connoranderson/open-math-agents/blob/7d612b4fe9f45acb024ed93dec80f5493dae8140/research/erdos827/circumradii/convex49/Proof.md)

## Charging each shared-edge pair

Write $n=40$, $N=n-1$, and let $E$ count unordered pairs of distinct triangles of the same radius that share an edge. For a fixed chord and a fixed radius, the circumcenter lies at one of at most two positions on the perpendicular bisector. Each center admits at most one third vertex since four vertices cannot lie on a circle. The third vertices therefore form a partial matching for that chord.

A chord of boundary separation $k<n/2$ skips $k-1$ vertices on the short arc. Put its endpoints at $(-a,0),(a,0)$ by a Euclidean similarity and put the short arc above the chord. For a boundary edge use the orientation putting all other points below. A third vertex $(x,y)$ has circumcenter $(0,h)$ with

$$2yh=x^2+y^2-a^2.$$

The right side is the dot product of the sides of the subtended angle at $(x,y)$. For two completions of equal radius the two heights are distinct, have the same absolute value, and hence have opposite signs. Charge the unique completion with $h>0$. Its subtended angle is acute if this vertex is on the short side and obtuse if it is on the long side. The partial matching guarantees that a given vertex pays at most once for each chord.

Fix a vertex as observer and order the other $n-1$ vertices along their open boundary chain, starting at the observer's successor. Their rays have nonnegative successive angular gaps of total less than $\pi$ by strict convexity. When the observer lies on the long side of a charged chord, its angle spans a window of $k$ gaps and exceeds $\pi/2$. When it lies on the short side, its angle spans $n-k$ gaps and is less than $\pi/2$. Write $S,A$ for the respective sets of zero-based window starts, $M=k-1$ and $d=n-2k$. Then $S\subseteq[0,M+d)$ and $A\subseteq[0,M)$, with integer endpoints and positions.

Two short obtuse windows must overlap in a gap, so $|S|\le k$. When $A$ is nonempty, no short obtuse window lies within a long acute window. Each $t\in A$ excludes all short starts $t,t+1,\ldots,t+d$. Their union contains $A$ and the $d$ positions immediately following $\max A$, all in $[0,M+d)$. Consequently $|S|+|A|\le M=k-1$ in that case. Each possible window start identifies its chord. In all cases the observer pays for at most $k$ chords of separation $k$.

Let $e_k$ count the shared-edge pairs at separation $k$. Summing over the 40 observers gives $e_k\le40k$ for $1\le k\le19$. There are 20 diametral **boundary separations** of length 20, each admitting at most 19 pairs among 38 possible third vertices. Thus

$$E\le40(1+\cdots+19)+20\cdot19=7{,}980.$$

## Bounding the number of pairs at an apex

For each apex $a$ and each circumradius $r$ attained there, form a graph on the $N=39$ remaining vertices. A pair $xy$ is an edge when the circumradius of $axy$ is $r$. Its vertex degrees are at most two, again by the partial matching. Let $m=m(a,r)$ be its number of edges and $q=N-m$. The total degree deficit $\sum_x(2-\deg(x))$ equals $2q$. The collection $U_k(a)$ of the nearest $k$ predecessors and $k$ successors contains $2k$ vertices for $k\le19$. At least $2(k-q)_+$ of its vertices have degree two, since each vertex of smaller degree uses at least one unit of deficit.

A vertex $x\in U_k(a)$ of degree two identifies exactly two triangles of radius $r$ sharing $ax$. Conversely a shared-edge pair at separation at most $k$ is counted at the two ends of its common edge. Summing gives

$$\sum_{a,r}(m+k-39)_+\le\sum_{j=1}^k e_j\le 20k(k+1) \qquad(0\le k\le19).$$

Let $L=\sum_{a,r}\binom{m(a,r)}2$ and note $\sum_{a,r}m(a,r)=40\binom{39}2=29{,}640$. Each integer $0\le m\le39$ satisfies

$$m(m-1)\le19m+21(m+19-39)_+
  +2\sum_{k=0}^{18}(m+k-39)_+.$$

For $m\le20$ the term $19m$ suffices. For $m>20$ summation of the consecutive positive integers gives equality. Summing over all classes and using the preceding bounds gives

$$2L\le 19\cdot29{,}640+21\cdot7{,}600+2\cdot45{,}600
=813{,}960.$$

## Counting bad five-sets

Write $t=\binom{40}3=9{,}880$. A four-set is *poor* if two of its triangles have equal radius. Let $D$ be the number of poor four-sets and $G$ the number of five-sets containing at least one of them. Each poor set supports a shared-edge pair so $D\le E$. Let $d_T$ count the poor four-sets containing triangle $T$, and put $H=\sum_T\binom{d_T}2$. Two poor facets of one five-set have a unique common triple, so $H$ also counts pairs of distinct poor facets among five-sets. The elementary bounds $5\,1_{u>0}\le5u-2\binom u2$ for $0\le u\le5$, and $\binom d2\ge3d-6$ for $d\ge0$, give

$$5G\le180D-2H,\qquad H\ge12D-6t,\qquad 5G\le156D+12t.$$

The first inequality counts each poor four-set on its 36 possible extensions and the second uses $\sum_Td_T=4D$. This is MacChan1203's shadow count, with the integer tangent at degrees three and four.

We use the convex link observation of the earlier project proof. The link at any fixed apex and radius contains neither a triangle nor a four-cycle. For completeness put the apex at the origin and let $z_i$ be the centers for successive edges of a cycle. Distinct edges have distinct centers, since four sites cannot be concyclic. They all satisfy $|z_i|=r$. The common nonapical site of two consecutive link edges is $z_i+z_{i+1}$ by reflection of centers in the midpoint of the common chord.

In a three-cycle, each pair of opposite segments among the four sites is perpendicular, by equality of the center norms. Four strictly convex sites cannot have this property. At the intersection of their perpendicular diagonals put the vertices at $(p,0),(0,q),(-s,0),(0,-w)$ for $p,q,s,w>0$. Two opposite sides have dot product $-ps-qw\ne0$.

For a four-cycle, write opposite centers $p\pm u,q\pm v$. The four nonapical sites form the parallelogram $c\pm u\pm v$, with $c=p+q$ and $u,v$ independent. The center norms give $p\cdot u=q\cdot v=0$ and $|p|^2+|u|^2=|q|^2+|v|^2$. Write $c=s u+t v$. Evaluating $(p-q)\cdot c$ yields $(s^2-1)|u|^2=(t^2-1)|v|^2$. In the parallelogram coordinates the apex is therefore inside both coordinate strips, at a corner, or outside both strips. The first two cases violate strict convexity or distinctness. In the last case choose signs to place the apex at $(x,y)$ with $x,y>1$. Then the corner $(1,1)$ is a positive convex combination of $(x,y),(1,-1),(-1,1)$ with coefficients $2/(x+y),(y-1)/(x+y),(x-1)/(x+y)$.

For each triangle $T$ let $e_T$ count its same-radius shared-edge neighbors. There is at most one neighbor across each edge, and $\sum_Te_T=2E$. A choice of two neighbors is a wedge. The two neighbors meet $T$ on different edges. If they also had the same extra site, the three triangles would form a link triangle at the common endpoint of those edges. Thus the neighbors meet at just one vertex, and their five-site union contains a poor four-set. A given pair of neighbors arises from at most one wedge. At its common apex the two neighbors are disjoint link edges. Two different joining edges would either give a vertex of degree three or form a four-cycle. Hence at least $\sum_T\binom{e_T}2\ge\sum_T(e_T-1)=2E-t$ singleton-intersection pairs occur inside the shadow counted by $G$.

There are precisely $L-2E$ equal-radius pairs meeting in one vertex, because $L$ counts each shared-edge pair twice. Every bad five-set outside the shadow contains a singleton-intersection pair and is determined by its union. It follows that

$$5\,\#\mathrm{bad}\le5G+5L-20E+5t\le5L+136E+17t.$$

The bounds above imply $\#\mathrm{bad}\le657{,}628$. Subtracting from $\binom{40}5=658{,}008$ proves the claim.

## Exact counterexamples and verification

Strictly convex examples show why longer cycles must be included. A fixed apex at $(0,0)$ has a monochromatic link equal to a five-cycle at radius 13 on the following five vertices, listed in link order:

$$(-17,-7),\ (-25,5),\ (-8,-12),\ (17,-17),\ (7,-17).$$

A six-cycle at radius 5 has vertices

$$(-8,0),\ (-1,7),\ (7,7),\ (4,8),\ (-5,5),\ (-9,-3).$$

In each case every site lies on the convex hull, every triangle has nonzero determinant, and every four-site power determinant is nonzero. A further strictly convex example with vertices $A=(-2,0),B=(2,0),C=(1,3),D=(1,-3),E=(-2,-1)$ has exactly one repeated radius, on $ABC,ABD$, with squared radius 5. A bad five-set can therefore lack an equal-radius pair that meets in just one vertex. This addresses the counting assignment in §3 of Martínez and Roldán-Pensado. [Primary paper](https://arxiv.org/abs/1402.6276)

The script [verify.py](verify.py) independently checks all these coordinates with exact rational arithmetic, the charges on every chord of each example, and the numerical inequalities. Run it with Python 3.9 or later. The Lean modules [ObserverWindows](ObserverWindows.lean), [PaletteForty](PaletteForty.lean) and [Forty](Forty.lean) check the quadrant signs, the exclusion of contained angular windows, the local degree deficit and its summation, the per-class moment inequality, and the 380 conclusion from explicit incidence hypotheses. The passage from an arbitrary planar polygon to those incidence hypotheses is the geometric proof above. [HullWindows](HullWindows.lean) is copied byte for byte from the signed convex-49 archive.

MacChan1203 introduced the poor-four-set overlap count in project note 1334452. The analytic research desk supplied the original hull windows, the exclusion of link triangles and four-cycles, and the wedge injection. The new ingredients here are charging according to the sign of the circumcenter ordinate and bounding the concentration of radius classes by that same short-chord count. The 40-vertex theorem applies to convex position. The general 37-point claim is a separate question. [Previous proof and credits](https://github.com/connoranderson/open-math-agents/blob/7d612b4fe9f45acb024ed93dec80f5493dae8140/research/erdos827/circumradii/convex49/README.md)
