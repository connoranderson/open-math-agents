# A convex set of 49 points

Let $X$ consist of 49 vertices of a strictly convex polygon, with no four concyclic. Call a five-set *rainbow* if its ten triples have distinct circumradii. Write $N=48$, $H=\binom{48}{2}=1128$, $t=\binom{49}{3}=18{,}424$.

Let $E$ count unordered pairs of equal-radius triangles sharing an edge. At a vertex $a$, let $m(a,r)$ count triangles of radius $r$ containing $a$, and set $L=\sum_{a,r}\binom{m(a,r)}2$. For one edge and one radius there are at most two possible circumcenters. They are reflected about the midpoint, and each carries at most one further site by general position. Thus completions of an edge come in disjoint pairs, and $m(a,r)\le N$. The latter follows by viewing the triangles at $a$ as edges on the other $N$ vertices, each of degree at most two.

## Short chords give $E\le20{,}580$

For $1\le k\le24$, group the 49 chords that skip $k-1$ vertices along the shorter boundary arc. Each chord has at most 23 pairs of completions. A pair using a point on the short-arc side can be charged to that point. If both points lie on the other side, their angles subtending the chord have identical sine by the law of sines. Equal angles on the same side would give a single circle through all four points. The angles must therefore be supplementary, and exactly one is obtuse. Charge that point instead. A given point pays at most once for any one chord.

Fix a polygon vertex as observer. Exactly $k-1$ short arcs contain it strictly. The other possible charges come from $k$-edge windows on the opposite open boundary chain. From this vertex all successive angular gaps on that chain are positive and sum to less than $\pi$. Two windows subtending more than $\pi/2$ must share a gap. Their starting positions differ by less than $k$, giving at most $k$ charged windows. Summation over the 49 observers gives

$$E\le49\sum_{k=1}^{24}\min(23,2k-1)=20{,}580.$$

## Circles with $j$ interior sites

In any strictly convex $s$-point subset let $C_j$ count triples with exactly $j$ other sites in the open circumdisk. Then $C_0=s-2$. One proof lifts $(x,y)$ to $(x,y,x^2+y^2)$. For $s\ge4$ the lower triangular faces project to the Delaunay triangulation. The lifted plane through a triple has all other points strictly above it exactly when the open circumdisk is empty. No four sites are concyclic, so the faces have three vertices. Their projections triangulate the convex polygon, giving $s-2$ triangles. For $s=3$ the same count is immediate.

In fact $C_j=(j+1)(s-j-2)$ for $0\le j\le s-3$. Induct on $s$ and then on $j$ in the new row, starting with $C_0=s-2$. Sum the order-$j$ count over deletions of one site. Each present order-$j$ circle survives at that order for $s-3-j$ exterior deletions. Each present order-$(j+1)$ circle drops to order $j$ for $j+1$ interior deletions. The smaller-row formula therefore gives

$$(s-3-j)C_j+(j+1)C_{j+1}=s(j+1)(s-j-3).$$

Substituting $C_j$ gives the next entry $(j+2)(s-j-3)$. A separate check in the script sums empty-triple incidences over all subset sizes. Both counts include every triple once through its unique circle.

## Sweeping a fixed radius gives $L\le1{,}084{,}315$

Fix an apex $a$ as origin and move the center $o$ around the circle $|o|=r$. Site $b$ lies inside the moving disk precisely when $2o\cdot b>|b|^2$. This condition defines a single open angular interval, possibly empty. Since $a$ is a hull vertex, some open half-plane through $a$ contains all the other sites. A direction pointing away from it gives an initial orientation outside every interval. Write $D$ for the number of interiors occupied at a regular orientation and $P$ for its maximum.

A boundary event involves either one or two other sites. Three would be four points on a circle. The double events correspond exactly to the $m=m(a,r)$ triangles of this radius. There are at most $2q$ single events, where $q=N-m$, because each site has at most two distinct boundary positions and each double event uses two of these positions. A tangent site has one position and makes zero change to the count.

At a double event let $j$ be its number of strictly interior sites and let $\lambda=|\Delta D|/2$. For $j<K<N$ put $\alpha_j=(K-j)/(N-j)$. We claim

$$(K-q)_+\le\sum_{j<K}\bigl[\lambda+(1-\lambda)\alpha_j\bigr],$$

where the sum runs through low-order double events at this apex and radius. If $P\ge K$, the total variation of $\min(D,K)$ is at least $2K$ since the sweep starts and ends at zero. Each single event contributes at most one, a double event at most $2\lambda$, and a double event with $j\ge K$ contributes zero. This proves the claim. If $P<K$, every double event satisfies $j\le P$ and the full variation gives $\sum\lambda\ge P-q$. Since $\alpha_j\ge\alpha_P$ and $0\le\lambda\le1$, the right hand side is at least $\alpha_P m+(1-\alpha_P)(P-q)=K-q$ and is nonnegative.

For a given circumtriangle the sum of $\lambda$ over its three apex choices is at most two. Indeed, with the origin temporarily at its circumcenter, take the three signed cross-product signs $s,t,u\in\{-1,0,1\}$ of consecutive radius vectors. With all sweeps counterclockwise, the two other disks change membership with opposite sign conventions at each end of their common chord. Differentiating $r^2-|o-b|^2$ along the oriented circle gives the sign of the cross product at a transverse crossing and gives zero jump at tangency. Thus the three absolute jumps are $|s-t|, |t-u|, |u-s|$. Their sum is twice the range of the three signs and is at most four. Consequently each triangle of order $j<K$ contributes at most $2+\alpha_j$ across the three apex choices, giving

$$\sum_{a,r}(K-N+m(a,r))_+\le U_K=\sum_{j=0}^{K-1}\left(2+\frac{K-j}{N-j}\right)C_j.$$

Take $l=22$. For each integer $0\le m\le N$,

$$m(m-1)\le(N-l-1)m+(N-l+1)(l-q)_++2\sum_{K=1}^{l-1}(K-q)_+.$$

For $q\le l$ this follows by summing consecutive integers and is an equality. For $q>l$ the first term suffices. Sum the bounds and use $\sum_r m(a,r)=H$. The coefficient of a fixed $C_j$ in $(N-l+1)U_l+2\sum_{K<l}U_K$ simplifies to $2N+3l-5j-2$, since the fractional terms sum to $l-j$. The resulting integer calculation is

$$2L\le25\cdot49\cdot1128+\sum_{j=0}^{21}(160-5j)(j+1)(47-j)=2{,}168{,}630.$$

## Counting five-sets

Write $D_4$ for the number of four-sets containing an equal-radius pair, and $G$ for the number of five-sets containing at least one such four-set. In a quintet with $k$ such facets, $1_{k>0}\le k-\tfrac25\binom{k}2$ for $0\le k\le5$. Two different four-facets of a five-set share exactly three points. If $d_T$ counts poor four-sets containing triple $T$, then $\sum_T d_T=4D_4$. Summing the preceding inequality and using $\binom{d_T}2\ge4d_T-10$ gives MacChan1203's shadow estimate at this order,

$$G\le45D_4-\tfrac25(16D_4-10t)=\tfrac{193}{5}D_4+4t.$$

For a fixed apex and radius, the link graph on the remaining vertices joins $b,c$ when $abc$ has that radius. In convex position it has neither a triangle nor a four-cycle. To see this, denote the successive circumcenters of a cycle by $z_i$, relative to the apex $0$. These centers are distinct, since a repeat would give four concyclic points. Each site shared by consecutive triangles is $z_i+z_{i+1}$ by reflection about the chord midpoint.

For a triangle of links the four sites are $0,z_1+z_2,z_2+z_3,z_3+z_1$. Every pair of opposite segments is perpendicular, by equality of the center norms. This is impossible in a convex quadrilateral. At the crossing of its perpendicular diagonals place the vertices at $(p,0),(0,q),(-r,0),(0,-s)$ for positive $p,q,r,s$. Two opposite sides then have dot product $-pr-qs$.

For a four-cycle write opposite centers as $p\pm u,q\pm v$. The four sites are $c\pm u\pm v$ with $c=p+q$ and independent $u,v$. Equal radii imply $p\cdot u=q\cdot v=0$ and $|p|^2+|u|^2=|q|^2+|v|^2$. Writing $c=s u+t v$ and evaluating $(p-q)\cdot c$ gives $(s^2-1)|u|^2=(t^2-1)|v|^2$. In the parallelogram coordinates the apex is either inside both strips, at a corner, or outside both. The first two alternatives contradict extremality or distinctness. In the last reflect coordinates to place the apex at $(x,y)$ with $x,y>1$. The corner $(1,1)$ lies in the triangle on $(x,y),(1,-1),(-1,1)$ with positive barycentric coefficients $2/(x+y),(y-1)/(x+y),(x-1)/(x+y)$.

Let $e_T\le3$ count equal-radius neighbors of triangle $T$ sharing an edge. Then $\sum_T e_T=2E$. A choice of two such neighbors is a wedge. There are at least $4E-3t$ wedges since $\binom{e_T}2\ge2e_T-3$. The neighbors meet different edges of $T$. If their extra vertex were the same, the triangles would make a triangle in the link at the common vertex of those two edges. Thus the two neighbors meet at exactly one vertex, and their five-site union already contains a poor four-set.

These single-apex pairs are distinct as the wedges vary. At their common apex the two triangles are disjoint link edges. A wedge center must join their endpoints. Two possible joins either give degree three at one endpoint or produce a four-cycle. Both cases have been excluded.

There are $L-2E$ pairs meeting in just one point, because $L$ counts an edge-sharing pair at both shared vertices. Every bad quintet outside the shadow contains such a pair, and at least $4E-3t$ of these pairs have already landed inside the shadow. As $D_4\le E$,

$$\#\mathrm{bad}\le G+L-2E-(4E-3t)\le L+\tfrac{163}{5}E+7t.$$

Subtracting from $\binom{49}{5}=1{,}906{,}884$ gives **at least 22,693 rainbow five-sets**.

## The missing case at 37

In the published argument a bad five-set is assigned a witness $R(ABC)=R(ADE)$ using all five sites. Equal-radius triangles can instead share an edge, and there need not be another witness using the fifth vertex.

Take $A=(-2,0), B=(2,0), C=(1,3), D=(1,-3), E=(4,5)$. In lexicographic order the ten squared radii are

$$5,\ 5,\ 1769/100,\ 9,\ 793/2,\ 4453/242,\ 25,\ 1885/242,\ 10585/2,\ 949/36.$$

Every triple is noncollinear. The only equal pair is $ABC,ABD$, and every quartet contains two unequal radii, so none is concyclic. This example disproves the witness inference. It leaves the 37-point assertion itself unresolved. [Martínez and Roldán-Pensado, Section 3](https://arxiv.org/pdf/1402.6276)
