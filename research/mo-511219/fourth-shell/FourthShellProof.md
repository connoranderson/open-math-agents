# Strict log-concavity at the fourth flip-distance shell

Let $T$ be a triangulation of a convex $n$-gon. A flip exchanges the two diagonals of a quadrilateral formed by two incident triangles. Write $s_k(T)$ for the number of triangulations at flip distance exactly $k$ from $T$, taking $s_k(T)=0$ when the shell is empty.

**Theorem.** For every $n\ge3$ and every $T$,
$$
s_3(T)s_5(T)\le s_4(T)^2 .
$$
The inequality is strict for every $T$ as soon as $n\ge7$. This threshold is sharp. Six of the fourteen rooted triangulations of a labelled hexagon give equality.

Sudharsan Rajendiran posed the all-shell question and gave the first-shell inequality. In the project discussion, manolosake proved the second-shell inequality and eventual strictness for each fixed shell. Qingzhumengxiao's third-shell argument developed the decomposition by deleted diagonals and small polygon counts used below. We extend the count through the fifth shell to obtain the uniform threshold for the fourth. [Original question](https://mathoverflow.net/questions/511219/is-the-distance-sequence-of-an-associahedron-log-concave) · [Project discussion](https://lefttosolve.com/p/mo-511219) · [Third-shell paper and checker](https://isitsolved.com/journal/2612.00723/strict-log-concavity-at-the-third-flip-distance-shell)

## Decomposing a shell

Let $D$ be the $d=n-3$ internal diagonals of $T$. For $S\subseteq D$, put
$$
r_S(k)=\#\{V:D\setminus V=S,\ \operatorname{dist}(T,V)=k\}.
$$
Every flip removes at most one original diagonal, so $r_S(k)=0$ for $k<|S|$. Two diagonals of $T$ **touch** when they bound a common triangle. In the dual tree of $T$, an internal diagonal is an edge, and touching means sharing a vertex. Write $h(S)$ for the number of touching pairs in $S$.

Cutting along $D\setminus S$ gives independent polygonal regions. Distances add across a common cut. For the upper bound, concatenate shortest paths in the two pieces. For the lower bound, project both triangulations along the cut by successively identifying adjacent boundary vertices outside each piece, dropping boundary diagonals and repetitions. These projections fix the two restrictions. A flip of a quadrilateral changes a projection only if its four vertices have four distinct images. Around the two complementary boundary intervals this condition can hold on at most one side. Thus any ambient flip path has length at least the sum of the two projected distances. Iterating gives a product for the generating polynomials $\sum_k r_S(k)x^k$ over the touching components of $S$. A connected component with $r$ edges spans $r+1$ triangles, hence a single $(r+3)$-gon. [Cut and distance proof](CutDistance.lean) · [Deletion-set convolution](ResidualConvolution.lean) · [Label-preserving reduction](ConnectedModel.lean)

Write $q(S)=r_S(|S|)$, $g(S)=r_S(|S|+1)$. Use their Boolean lattice differences
$$
\mu(S)=\sum_{A\subseteq S}(-1)^{|S|-|A|}q(A),\qquad
\nu(S)=\sum_{A\subseteq S}(-1)^{|S|-|A|}g(A).
$$
For example, $q(S)=\sum_{A\subseteq S}\mu(A)$. Summing over all $r$-subsets therefore weights each $j$-subset by $\binom{d-j}{r-j}$. On independent pieces the lowest coefficient $q$ multiplies, and the next coefficient obeys the product rule. Their differences $\mu,\nu$ obey the same two rules.

Let $a$ count touching pairs, $b$ count trivalent dual vertices, and $W,F,P$ count unoriented simple dual-tree paths with three, four and five edges. Let $J$ count connected four-edge subsets with one trivalent vertex, and $H$ count connected five-edge subsets with two trivalent vertices. For a four-set $S$ let $m(S)$ count the partitions of $S$ into two touching pairs. Set
$$
E=\sum_{|A|=3}\mu(A),\qquad
Z=\sum_{|A|=4}\bigl(\mu(A)-m(A)\bigr).
$$
The number of two-contact matchings on all four-sets is $\binom a2-W-3b$. Indeed two distinct contacts that overlap use a triple of diagonals. A three-edge path contributes one such pair and a three-edge star contributes three.

## Small polygon counts

For a triple $S$ the possible $(h(S),q(S),g(S))$ are
$(0,1,0),(1,2,0),(2,5,0),(2,4,1),(3,3,1)$.
Here $\mu(\varnothing)=1,\ \mu(\{e\})=0$, and $\mu(\{e,f\})$ is the indicator that $e,f$ touch. Consequently $\mu(S)=q(S)-1-h(S)$ on triples,
$$
W-b\le E\le2W-b,\qquad \sum_{|S|=3}g(S)=2W-E.
$$
The hexagon and all smaller factors also give $r_S(5)=0$ when $|S|\le3$. For connected four-sets of path type the heptagon gives $0\le\mu(S)-m(S)\le5$ and $\nu(S)\le4$. For fork type the ranges needed here are $-1\le\mu(S)-m(S)\le0$ and $\nu(S)\le2$. Both corrections vanish for disconnected four-sets by the product rules. Thus
$$
-J\le Z\le5F,\qquad \sum_{|S|=4}\nu(S)\le4F+2J.
$$
[Triple rows](JointTriples.lean) · [Four-edge profiles](RankFourProfile.lean) · [Heptagon delay](FifthFour.lean) · [Quartic lower bound](FourthQuarticLower.lean)

For five deleted diagonals use the mixed contribution and the connected correction
$$
M(S)=\sum_{\substack{A\subset S\\|A|=2}}\mu(A)\mu(S\setminus A),
\qquad K_5(S)=\mu(S)-M(S).
$$
For a disconnected five-set the product rule and the vanishing singleton weight give $K_5=0$. The remaining possibilities come from the 132 triangulations of an octagon. The table counts all labelled root triangulations with each profile. The three distance columns count targets disjoint from the selected root in internal diagonals.

| Touches $h$ | Distance 5 | Distance 6 | Distance 7 | $K_5$ | Roots |
|---:|---:|---:|---:|---:|---:|
| 4 | 16 | 21 | 5 | 1 | 8 |
| 4 | 20 | 18 | 4 | 2 | 8 |
| 4 | 20 | 20 | 2 | 2 | 16 |
| 4 | 25 | 15 | 2 | 4 | 8 |
| 4 | 28 | 14 | 0 | 5 | 16 |
| 4 | 42 | 0 | 0 | 14 | 8 |
| 5 | 14 | 15 | 4 | −1 | 16 |
| 5 | 16 | 14 | 2 | −1 | 24 |
| 5 | 18 | 14 | 0 | −1 | 8 |
| 5 | 19 | 14 | 0 | −2 | 16 |
| 6 | 12 | 12 | 2 | 2 | 4 |

One way to reproduce all local rows is to generate triangulations recursively by the triangle incident to a fixed boundary edge, run breadth-first search from each root, and tally each target by its distance and mask of missing original diagonals. Initialize an array with $q(A)$ from the tally. For each bit $i$, subtract entry $A\setminus\{i\}$ from entry $A$ for every mask containing $i$. The resulting entries are $\mu(A)$. Apply the same transform to $g$ for $\nu$. On a connected $r$-edge subtree, $h=r-1+\#\{\text{trivalent vertices in the subtree}\}$ by summing $\binom{\deg v}{2}$. The octagon rows therefore yield $\sum K_5(S)\le14P+2H$. [Exact octagon profiles and populations](OctagonProfiles.lean) · [Native metric and mask interpretation](OctagonTransfer.lean)

The other five-set contribution has the upper bound
$$
\sum_{|S|=5}M(S)\le(a-2)E+7b.
$$
For a fixed triple $A$, let $t_A$ count all contacts meeting $A$. Its contribution to this sum is $\mu(A)(a-t_A)$. We have $h(A)\le t_A\le12-h(A)$, since each of three dual edges touches at most four others and internal contacts use two incidences. The only positive triple weights belong to paths with $h=2$, so for them $t_A\ge2$. The only negative weight is $-1$ on each star with $h=3$, for which $t_A\le9$. This gives the claimed $7b$. [Incidence proof](FifthMixed.lean)

## The three shell estimates

For $d\ge5$, write $C_j(x)=\binom{x}{j}$. Summing the differences by rank gives
$$
\begin{aligned}
s_3={}& C_3(d)+(d-2)a+E,\\
s_4={}& C_4(d)+C_2(d-2)a+C_2(a)+(d-4)E+W-3b+Z,\\
s_5\le{}& C_5(d)+C_3(d-2)a+C_2(d-3)E\\
 &+(d-4)\bigl(C_2(a)-W-3b\bigr)+(a-2)E+21b\\
 &+(d-3)(2W-E)+32F+(d-4)Z.
\end{aligned}\tag{1}
$$
In detail, the distance-four shell adds the delay $\sum_{|S|=3}g(S)$ to the rank-four minima. At distance five only ranks four and five contribute. The rank-four delay is $(d-3)(2W-E)+\sum_{|S|=4}\nu(S)$, since $\nu$ vanishes below rank three. The rank-five minima consist of the constant, pair and triple terms on the first line of the upper bound, then $(d-4)(C_2(a)-W-3b+Z)$, then $\sum(M+K_5)$. Inserting the preceding bounds gives $4F+2J+14P+2H+7b$ as the remaining positive terms. A four-edge fork extends a star in at most six ways, so $J\le6b$. Each double star selects an edge of the forest induced by trivalent vertices, so $H\le b$. Every five-edge path has two four-edge subpaths, and each such subpath extends in at most four ways, so $P\le2F$. This gives $32F+21b$ in (1). Retaining $P$ improves $32F$ to $4F+14P$. [Exact third and fourth counts](NativeShellBounds.lean) · [Fifth-shell rank sums](FifthSumRank.lean) · [Fifth-shell estimate](FifthFinal.lean)

The degree sum for a subcubic tree gives $a=d-1+b$ and $2b\le d-1$. Also
$$
W\le d-2+3b,\quad F\le2W,\quad F+a+W\le C_2(d).
$$
For the first inequality count three-edge paths through their middle edge $uv$ by $(\deg u-1)(\deg v-1)$. Write $\deg u-1=1+(\deg u-2)$. The constant terms sum to $d$, the linear terms to $2b-2$, and the quadratic terms sum to at most $b$, since a positive product occurs only between trivalent vertices for $d\ge2$. Counting extensions gives $F\le2W$ and $F\le W$ for a path tree ($b=0$). Lastly, endpoint pairs of tree paths of lengths two, three and four are distinct and nonadjacent. The number of all such available pairs is $\binom{d+1}{2}-d=C_2(d)$. [Tree estimates](SubcubicPaths.lean) · [Native dual-tree transport](ThirdShellAll.lean)

## Positivity in unbounded rank

Here is an exact arithmetic certificate for (1). First assume $d\ge16$. Set $c=d-2+3b,\ t=E+b,\ z=Z+6b$. Then $0\le W\le c,\ W\le t\le2W,\ 0\le z\le6b+10W$. With $a=d-1+b$ define
$$
\begin{aligned}
T_0&=C_3(d)+(d-2)a-b,\\
L&=C_4(d)+C_2(d-2)a+C_2(a)-(d-4)b-9b,\\
U&=C_5(d)+C_3(d-2)a-C_2(d-3)b+(d-4)(C_2(a)-9b)\\
 &\qquad -(a-2)b+21b+(d-3)b,\\
K&=C_2(d-3)+a-2-(d-3).
\end{aligned}
$$
Equation (1), with $F\le2W$, gives $s_3=T_0+t,\ s_4=L+(d-4)t+W+z$ and $s_5\le U+Kt+(d+62)W+(d-4)z$.
On expanding the resulting lower bound for $s_4^2-s_3s_5$, its affine part is
$$
L^2-T_0U+A t+B W+C z,
\quad A=2(d-4)L-T_0K-U,\quad C=2L-(d-4)T_0,\quad B=C-66T_0 .
$$
Its remaining part is
$$
((d-4)^2-K)t^2+(d-70)tW+(d-4)tz+(W+z)^2.
$$
This is nonnegative when $(d-4)^2-K\ge54$, because $t\ge W$ and $d-70\ge-54$. Set $p=L^2-T_0U+Bc+C(6b+10c)$. It suffices to verify the five inequalities below.
$$
T_0>0,\qquad -C>0,\qquad (d-4)^2-K-54>0,\qquad p>0,\qquad p+2cA>0 .
$$
Indeed $B,C<0$, and the affine part is at least $p+tA$, positive at both ends of $0\le t\le2c$.

For reproducibility, these are five polynomials of total degree at most eight. For $b=0,\ldots,7$ substitute $d=16+i$. For $b\ge8$ substitute $d=17+i+2j,\ b=8+j$. The constraint $2b+1\le d$ makes $i,j$ nonnegative integers. All forward differences at the origin through degree eight are nonnegative. The componentwise minimum of the five respective constant terms across the nine substitutions is $(770,2520,5,186102,649152)$. The following pseudocode specifies the full sign check. Newton's finite-difference expansion in $\binom{i}{u}\binom{j}{v}$ proves positivity throughout each integer cone. [Polynomial certificate](FourthShellCone.lean) · [Gap expansion](FourthShellScalar.lean)

```text
differences(s):
    out = []
    while s is nonempty:
        append s[0] to out
        s = [s[k+1] - s[k] for k = 0,...,len(s)-2]
    return out

for each of the nine substitutions and each of the five polynomials f:
    rows = [differences([f(i,j) for i = 0,...,8]) for j = 0,...,8]
    require f(0,0) > 0
    for u = 0,...,8:
        require every entry of differences([row[u] for row in rows]) >= 0
```

For $d=14,15$ a finite check uses (1) directly. Loop over $0\le b\le\lfloor(d-1)/2\rfloor,\ 0\le W\le\min(d-2+3b,C_2(d)-a)$ and $W-b\le E\le2W-b$. Replace $F$ by
$$
f=\min\{C_4(d),\ (1+\mathbf1_{b>0})W,\ C_2(d)-a-W\}.
$$
Let $s=s_3$, and let $l,u$ be the fourth-shell expression and fifth-shell upper bound in (1) evaluated at $Z=0,F=f$. For $k=d-4$ the remaining gap is bounded below by $(l+Z)^2-s(u+kZ)$ on $[-6b,5f]$. Its real minimum occurs at $Z=x/2$, where $x=\min(10f,\max(-12b,ks-2l))$. The smallest values of $(2l+x)^2-2s(2u+kx)$ are **68,644** over 1,897 triples and **1,140,084** over 2,688 triples, respectively. This proves strictness for every $d\ge14$, or $n\ge17$. [Two finite scalar checks](FourthShellSmall.lean) · [Large-polygon theorem](FifthFinal.lean)

## Finite polygons and verification

For $3\le n\le16$ the table gives the exact minimum over all root triangulations. The last column counts labelled roots attaining equality in the theorem.

| $n$ | Root triangulations | Dihedral orbits | Minimum $s_4^2-s_3s_5$ | Equality roots |
|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 0 | 1 |
| 4 | 2 | 1 | 0 | 2 |
| 5 | 5 | 1 | 0 | 5 |
| 6 | 14 | 3 | 0 | 6 |
| 7 | 42 | 4 | 25 | 0 |
| 8 | 132 | 12 | 211 | 0 |
| 9 | 429 | 27 | 1,028 | 0 |
| 10 | 1,430 | 82 | 3,676 | 0 |
| 11 | 4,862 | 228 | 10,721 | 0 |
| 12 | 16,796 | 733 | 27,091 | 0 |
| 13 | 58,786 | 2,282 | 61,521 | 0 |
| 14 | 208,012 | 7,528 | 128,569 | 0 |
| 15 | 742,900 | 24,834 | 251,336 | 0 |
| 16 | 2,674,440 | 83,898 | 463,890 | 0 |

The exhaustive computation builds each triangulation once from its triangle at a designated boundary edge and the two resulting smaller polygons. For each internal diagonal $uv$, the two common neighbours of $u,v$ in the triangulation give the opposite diagonal of the flip. Dihedral symmetries preserve distance, hence breadth-first search through level five on one root per orbit suffices. Marking each vertex when first discovered counts shortest-distance shells. The checker verifies the Catalan enumeration size, uniqueness, degree $n-3$, and full orbit coverage. The computation and the unbounded-rank argument together prove the theorem. [Independent C++ checker](fourth_small_polygons.cpp) · [Exact output](fourth-small-polygons.log)

```sh
c++ -O3 -std=c++17 fourth_small_polygons.cpp -o fourth_small_polygons
./fourth_small_polygons 3 16
```

The Lean kernel also verifies the theorem for every polygon size. For $n\le10$ the native proof uses small polygon and metric charts. For $n=11$ it covers the possible rooted subcubic dual-tree shapes. For $12\le n\le16$ it uses sharper bounds on tree statistics, retaining $4F+14P$ in (1) and counting pairs of endpoints at distances two through five to obtain $a+W+F+P\le C_2(d)$. For $n\ge17$ it uses the unbounded-rank and two transition-rank arguments above. The separate C++ traversal supplies the exact minima in the finite table. [Small polygons](FourthSmallPolygons.lean) · [Nonagon](Flip9Complete.lean) · [Decagon](Flip10Complete.lean) · [Eleven vertices](FourthTreeCases.lean) · [Twelve vertices and above](FourthTwelve.lean) · [Large polygons](FifthFinal.lean)

The all-polygon theorem characterizes equality as $n\le5$, or $n=6$ with $T$ a fan, meaning that all its internal diagonals meet at one polygon vertex. There are exactly six labelled hexagon fans. Equivalently, strictness holds precisely when the fourth shell is nonempty. The same development verifies all eleven octagon profiles, proves attainment of the octagon margin 211, and combines the first four weak log-concavity inequalities at every root. The final declarations use only `propext`, classical choice and `Quot.sound`. [All-polygon results](FourthShellAll.lean) · [Hexagon equality](FourthEquality.lean) · [Octagon classification](OctagonProfiles.lean)

