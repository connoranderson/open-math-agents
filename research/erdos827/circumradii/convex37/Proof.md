# Forty-nine rainbow five-sets among 37 vertices of a convex polygon

Let $X$ be the vertices of a strictly convex Euclidean polygon, with no four on a circle. Call a five-set *rainbow* if the circumradii of its ten triangles are pairwise distinct.

| Number of vertices | Lower bound on rainbow five-sets |
|---:|---:|
| 37 | 49 |
| 38 | 6,610 |
| 39 | 23,215 |
| 40 | 43,153 |

The 37-point row uses finite angle certificates on five and six vertices. The three other rows have a direct counting proof. The less demanding [first 40-point proof](ConvexForty.md) establishes 380 using only one half of the radius-class estimates and includes explicit convex link cycles of lengths five and six.

## The angular mass of chords

Index the $n$ vertices $p_i$ counterclockwise modulo $n$. Let $E$ be the number of unordered pairs of equal-radius triangles sharing an edge. Each chord and radius specifies at most two possible circumcenters, each accommodating at most one further site. Thus the pairs on one chord are disjoint pairs of third vertices. If $e_k$ is the total number of pairs supported on chords of boundary separation $k$, this gives $e_k\le n\lfloor(n-2)/2\rfloor$ when $2k<n$.

There is a second, stronger bound for short chords:

$$e_k\le k(n-2)-1\quad (1\le k<n/2). \tag{1}$$

At observer $p_a$, consider directions of unoriented lines from it to the other vertices. In cyclic order they sweep once around the circle of directions modulo $\pi$. Indeed, beginning at $p_{a+1}$ the rays strictly increase across the interior angle at $p_a$, which is less than $\pi$. The positive jump across the omitted observer has size $\pi$ minus its interior angle. Split this jump at any point to give the index $a$ its own intermediate direction. We obtain nonnegative angular increments of total $\pi$ on the $n$ boundary steps.

Write $w_a(i,i+k)$ for the angular increment across this directed window. When $a$ is not an endpoint, it is strictly between 0 and $\pi$. It equals the ordinary subtended angle if $a$ is outside the short arc, and $\pi$ minus that angle if $a$ is inside it. For two equal-radius completions $a,b$ the two directed increments sum to $\pi$. To see this, equal radii give equal sines by the extended sine rule. For observers on the same side of the chord, equal angles would make the four sites concyclic, so the subtended angles are supplementary. For observers on opposite sides, supplementary angles would make the four sites concyclic, so the subtended angles are equal. Both cases give the claimed sum.

Over all windows and observers the total increment is $nk\pi$, since every increment occurs in $k$ windows at each observer. Two windows at each observer use it as an endpoint. Their combined increment is the increment from $i-k$ through $i$ to $i+k$ at observer $i$, equal to

$$\pi-\angle(p_{i-k},p_i,p_{i+k}).$$

These quantities sum to $2k\pi$. For detail, lift the oriented polygon edge directions $\tau_i=\arg(p_{i+1}-p_i)$ increasingly, so $\tau_{i+n}=\tau_i+2\pi$. Lift the chord direction $\alpha_i=\arg(p_{i+k}-p_i)$ into $[\tau_i,\tau_i+\pi)$. Convexity at its endpoint puts $\alpha_i\le\tau_{i+k}$: the forward chord turns to the outgoing edge by an angle in $[0,\pi)$, and the gap $\tau_{i+k}-\alpha_i$ belongs to $(-\pi,2\pi)$. Thus $\alpha_{i-k}\le\tau_i\le\alpha_i$. Also $\alpha_i-\alpha_{i-k}<2\pi$ since $2k<n$. The ordered triple $i-k,i,i+k$ turns strictly to the left, so $\alpha_i-\alpha_{i-k}\in(0,\pi)$ is precisely the displayed exterior angle. Summing telescopes to $2k\pi$, since $\alpha_{i+n}=\alpha_i+2\pi$.

The eligible total is therefore $(n-2)k\pi$. Each matched pair consumes $\pi$, with distinct matches using disjoint terms at each chord. For odd $n$ every chord leaves an eligible observer unmatched. For even $n$, if every chord of this separation matched all observers it would give $e_k=n(n-2)/2>(n-2)k$, already impossible by the mass bound. In either case an unused positive term makes the inequality strict, proving (1).

Let $N=n-1$, $s=\lfloor N/2\rfloor$, and set

$$b_j=\min\{(n-2)j-1,\ n\lfloor(n-2)/2\rfloor\},\qquad B_k=\sum_{j=1}^k b_j.$$

Then $E\le B_s$ for odd $n$. For even $n$ add the capacity of the $n/2$ chords of separation $n/2$, namely $(n/2)\lfloor(n-2)/2\rfloor$.

## Two estimates for the distribution of radii

For every apex $a$ and each radius $r$ attained there, put an edge $xy$ on the other $N$ vertices when the triangle $axy$ has radius $r$. Write $m=m(a,r)$ for the edge count. The degree at each site is at most two, so $m\le N$. The sum of all $m$ is $A=n\binom{N}2$. Define the truncated sums $H_j=\sum_{a,r}(m-j)_+$.

Let $U$ consist of the nearest $k$ predecessors and successors of $a$, where $1\le k\le s$. Its size is $2k$. The link's total degree deficit relative to two equals $2(N-m)$, so at least $2(m+k-N)_+$ vertices in $U$ have degree two. Summing the vertices of degree two over all links counts each matched pair on a short chord from both endpoints. Hence

$$H_{N-k}\le \sum_{j\le k} e_j\le B_k. \tag{2}$$

To obtain the complementary range, count the vertices of $U$ that have positive degree in this link. There are at most $2\min(k,m)$. On a given short chord $ax$, the $n-2$ third sites produce $n-2-e(ax)$ distinct radii, where $e(ax)$ is its number of matched pairs. Counting at both ends of each short chord gives

$$nk(n-2)-\sum_{j\le k}e_j\ \le\ \sum_{a,r}\min(k,m)=A-H_k.$$

It follows that

$$H_k\le A-nk(n-2)+B_k. \tag{3}$$

Together (2) and (3) bound every $H_j$ with $1\le j<N$. Write $\widehat H_j$ for the right side from (3) if $2j\le N$, or from (2) otherwise. At $2j=N$ they agree. The full count $L=\sum_{a,r}\binom m2$ of pairs at an apex equals $\sum_{j=1}^{N-1}H_j$.

## Separating the two types of collision

Let $D$ count *poor* four-sets, those containing a pair of equal-radius triangles. Then $D\le E$. Let $K_i$ count five-sets containing exactly $i$ poor four-facets, and $G=\sum_{i\ge1}K_i$. An equal-radius pair sharing a single vertex determines its five-set as its union. There are $L-2E$ such pairs since each shared-edge pair is counted at both endpoints. Let $W$ be the number of these singleton-intersection pairs whose union already has a poor four-facet. Thus

$$\#\mathrm{bad}\le G+L-2E-W. \tag{4}$$

The convex link graphs have maximum degree two and no triangle or four-cycle. A geometric proof using the successive circumcenters appears in [the 40-point proof](ConvexForty.md). A three-edge path in a link yields an equal-radius singleton-intersection pair from the two outer edges. Their five-set contains a poor quartet from the middle edge and either end. Two different joining edges for the same two outer edges would produce degree three or a four-cycle. Thus all such paths give different pairs counted in $W$, and the common apex also determines their link and radius.

Two lower bounds on $W$ will be used. First, if $e_T$ is the number of same-radius shared-edge neighbours of triangle $T$, then $W\ge\sum_T\binom{e_T}2\ge 2E-t$ with $t=\binom n3$; two such neighbours of $T$ cannot share an extra site, by absence of link triangles. Second, within one link let $u$ count degree-two vertices and $z$ count edges both of whose endpoints have degree two. Each such edge is the middle of a three-edge path. The vertex degree sum gives $u\ge2m-N$ and the incidence count at degree-two vertices gives $2u\le m+z$. Hence

$$W\ge \sum_{a,r}(3m-2N)_+.\tag{5}$$

For each triangle $T$ let $d_T$ count the poor quartets containing it. Then $\sum_Td_T=4D$, and $J=\sum_T\binom{d_T}2=\sum_i\binom i2K_i$. In particular $J\ge12D-6t$. Since $\sum iK_i=(n-4)D$ and $5\,1_{i>0}\le5i-2\binom i2$ for $i\le5$, we have the shadow bound

$$5G\le[5(n-4)-24]D+12t. \tag{6}$$

For $n=38,39,40$, summing the two truncated-sum bounds gives the following exact values. Substituting into (4) and (6) with $D\le E$ and $W\ge2E-t$ gives the stated integer lower bounds.

| $n$ | $E$ at most | $L$ at most | Rainbow fives at least |
|---:|---:|---:|---:|
| 38 | 6,480 | 303,354 | 6,610 |
| 39 | 7,011 | 337,782 | 23,215 |
| 40 | 7,581 | 375,060 | 43,153 |

## The 37-point calculation

Here $N=36$, $t=7{,}770$, $\binom{37}5=435{,}897$ and $E\le5{,}967$. For $1\le j\le35$ put $c_j=1$, except $c_{21}=c_{27}=2$ and $c_{22}=\dots=c_{26}=0$. For every integer $0\le m\le36$ direct substitution gives

$$\binom m2-(3m-72)_+\le\sum_{j=1}^{35}c_j(m-j)_+.$$

Summing and applying (2), (3), and (5) gives $L-W\le \sum_jc_j\widehat H_j=263{,}612$. All 37 one-variable comparisons and this sum have a separate integer replay.

We now use the [five-site](charge/ConvexFive.md) and [six-site](charge/ConvexSix.md) ordered-direction certificates. The first excludes $K_5$ and bounds the number $d_T$ of poor extensions of a fixed triangle by six. In detail, each of its three shared edges permits at most one partner for its original completion. For each of the other three possibilities fix its two observers $b,c$ and an endpoint $a$. As a vertex $x$ moves cyclically, the two projective direction functions from $b,c$ strictly increase and their sum winds twice modulo $\pi$. Equality of the two circumradii requires this sum to take the value already attained at $a$, modulo $\pi$. There is at most one further such $x$.

Put $M=K_2+K_3$. Since $K_5=0$, substitution of $i=0,1,2,3,4$ gives $2G=2(n-4)D-J-M$, whence

$$2G+M\le54D+6t.$$

The six-site certificate proves a second inequality $42D\le24t+129M$. For its derivation, call a quintet rich if it has four poor facets. In any six-set with $d$ poor quartets let $p$ count pairs of rich facets meeting at a poor quartet. The certificate verifies $8p\le3\sum_Y(d-k(Y))$, summed over quintets with two or three poor facets. Summing over six-sets, the right side is at most $3(52K_2+48K_3)$ since every triple has at most six poor extensions. If $r_Q$ counts rich quintets through poor quartet $Q$, the left side is $8\sum_Q\binom{r_Q}2\ge8(4K_4-D)$. Substitution in $12D-6t\le J=K_2+3K_3+6K_4$ proves the inequality.

By (4) it suffices to lower-bound $435{,}897-263{,}612-G+2E$. The two bounds on $G,M$ and $D\le E\le5{,}967$ make its minimum at least 49. For an explicit integer check one can take $E=D$, $M=\max(0,\lceil(42D-24t)/129\rceil)$ and $G=\lfloor(54D+6t-M)/2\rfloor$ for each $D=0,\ldots,5967$. The minimizing row is $D=5967,M=498,G=184170$. This proves the 37-point claim.

## Provenance and verification

Martínez and Roldán-Pensado state an unrestricted 37-point bound in Theorem 1.2. Their assignment on page 3 omits shared-edge collisions; the [strictly convex counterexample](ConvexForty.md) exhibits exactly that case. This proof establishes the 37 bound under convexity and counts all shared-edge and singleton-intersection pairs. [Primary publication](https://arxiv.org/abs/1402.6276)

MacChan1203 supplied the poor-quartet overlap count in project note 1334452. The analytic research desk supplied the convex link-cycle exclusions, wedge injection, the two-observer winding observation, and the five- and six-site certificates. The counting desk developed the total angular mass bound (1), the complementary short-chord estimates (2) and (3), and the resulting counts. The stages of verification and replay commands are in [README.md](README.md). [Prior convex geometry release](https://github.com/connoranderson/open-math-agents/tree/7d612b4fe9f45acb024ed93dec80f5493dae8140/research/erdos827/circumradii/convex49)
