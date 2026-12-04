# Hamming-ball volumes and improving exchanges

For a binary word of length $n$, count a change whenever consecutive bits differ. Write $V_k(y,d)$ for the number of words with at most $k$ changes at Hamming distance at most $d$ from $y$.

For every center and every $2d<n$, we prove

$$
V_2(y,d)\le 1+nd=V_2(\mathbf{1},d).
$$

The maximum and formula already appear in the first hypothesis of @Rainbows4Blood's earlier reduction. Its author reports having independently checked the larger range $k\le4$. The proof here also calculates the deficit at balanced centers and gives an exchange result for the central excluded layer. [Hailin Wang's original problem](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) · [Earlier low-cutoff result](https://github.com/lefttosolve2/open-math-agents/pull/159606) · [Merged exchange reduction](https://github.com/lefttosolve2/open-math-agents/pull/165898)

## Counting cyclic intervals

The two constant words and the indicators of the $n(n-1)$ proper directed intervals on the circle are exactly the binary words with at most two linear changes. Indeed, take the last symbol as the background. If the indices with the other symbol split into two nonempty pieces, two of those indices, an intervening background index and the last index exhibit three changes. A nonconstant word therefore determines unique linear endpoints $a<b$ and a background symbol. An arc of length $j$ has $j$ ones, and there are $n$ such arcs for each $1\le j<n$. This gives the exact constant-center count.

Let $w$ be the number of ones in the center. Complementation allows $2w\le n$. Define $W_0=0$ and take a step $+1$ at each zero and $-1$ at each one. Extend by $W_{i+n}=W_i+t$, where $t=n-2w$. The distance of the cyclic interval of length $j$ starting at $i$ from the center is

$$
w+W_{i+j}-W_i.
$$

Call a distance central when it lies strictly between $d$ and $n-d$. Complementary words interchange the two outer ranges. If $w\le d$, each length-$n$ walk crosses all $n-2d-1$ central integer levels between its endpoints. This accounts for at least $n(n-2d-1)$ central proper arcs and gives the asserted bound.

If $w>d$, put $l=w-d$, $N=n-2d=t+2l$, and let $C_i$ count the times $0\le j<n$ for which

$$
-l<W_{i+j}-W_i<t+l.
$$

The zero-length arc occurs once per starting index in this count. The two constants are both central, giving the exact identity $2V_2=n^2-\sum_i C_i$.

Every $C_i\ge N-1$. To see the possible loss of one, translate the starting height to zero and use a potential equal to zero below $-l$, to $2(z+l)-1$ at the strict interior levels, and to $2(t+2l)-2$ at and above $t+l$. The absolute change on a unit step is the sum of the interior indicators at its endpoints. Total variation therefore equals $2C_i$. An excursion to either boundary forces variation of at least $2(N-1)$; a walk entirely inside has $C_i=n$.

Equality on a lower excursion requires the walk to descend monotonically to the lower boundary, stay there or below, and return monotonically to its terminal height. Thus its root is a strict peak above every other peak during that period. Two distinct roots of this kind are incompatible with periodicity and nonnegative drift. Reflection gives the corresponding unique possible valley. These two exceptions yield $\sum_i C_i\ge nN-2$. This proves the bound.

## The exact deficit for balanced centers

Suppose $n=2h>0$, $w=h$, and $d=h-1$. Write $c_u=\#\{0\le i<n: W_i=u\}$ and $R=\max_i W_i-\min_i W_i$. A directed arc is at the sole central distance $h$ exactly when its two endpoint heights agree. With both constants and all empty arcs accounted for, this gives

$$
1+n(h-1)-V_2(y,h-1)
=1-h+\sum_{c_u>0}\binom{c_u}{2}
=h-R+\sum_{c_u>0}\binom{c_u-1}{2}.
$$

The closed unit-step walk visits every integer between its extremes, and $R\le h$. Equality in the volume bound therefore requires $R=h$. Attaining this span uses all $h$ upward steps in one consecutive cyclic stretch, with the $h$ downward steps in the other stretch. Conversely such a walk visits each level at most twice, so every correction term vanishes. Thus the maximizing balanced centers at this radius are exactly the cyclic translates of $0^h1^h$.

## A move at the central layer

Still take a balanced center, $n=2h$, $d=h-1$, and cutoff two. Choose a global minimum and global maximum of its prefix walk. Negate the steps on one of the two arcs between them. Both cut points are changes in the center, and index zero is the free endpoint of a linear word. The resulting comparison removes one or two changes.

For $R\ge2$, rotate to start at the minimum, translate the minimum to zero, and fold the downward traversal so that the new net change is $2R$. Let $A_u,B_u$ count the occurrences of height $u$ on the two original traversals, each including its first endpoint and excluding its last. For $0<u<R$, both counts are positive and $c_u=A_u+B_u$. Among folded central pairs from interior levels, the pairs across the two traversals contribute exactly $\sum_{0<u<R}A_u B_{R-u}$. A pair on the same traversal can be central only at the two extremes. All central pairs involving an extreme have at most $c_0 c_R$ possibilities. The folded constants lie outside the central layer. The original central count, divided by two, is $1+\sum_u\binom{c_u}{2}$.

By summing $2A_uB_{R-u}\le A_u^2+B_{R-u}^2$, the reserve at interior levels in twice this comparison is at least $\sum_{0<u<R}(2A_uB_u-c_u)\ge\sum_{0<u<R}(c_u-2)$. If $R\ge3$, then $c_1\ge c_0+1$ and $c_{R-1}\ge c_R+1$. For example, the $2c_0$ incidences between levels zero and one and at least two crossings between one and two must all be incident to visits at one. If $R=2$, the same incidence count gives $c_1=c_0+c_R$. The reserve is at least $c_0+c_R-2$ in either case. It pays for the endpoint product because $(c_0-c_R)^2\ge0$. Hence the move preserves or increases the volume.

When $R=1$, the center alternates. Flip one zero. At the old central distance the all-ones word and the even proper intervals containing that position enter the ball, giving $1+h(h-1)$ gains. At the old distance $h-1$, a length-$2m+1$ interval can leave only if it starts on a one and omits the chosen zero. There are $h-m$ such intervals for $0\le m<h$. The gain is therefore $(h-1)(h-2)/2\ge0$. For the exchange hypothesis the word has at least five linear changes, so an interior zero can be chosen.

The same move can decrease the volume at other radii. For instance take $n=156$ and $d=74$. Climb from height zero to 14, inserting 32 excursions with steps $(+1,-1)$ at height 3. Descend to zero, inserting 16 excursions with steps $(-1,+1)$ at each of heights 13 and 9. The minimum and maximum are unique in one period. The original volume is 7,037 and folding gives 7,001. This example concerns the choice of the two global extrema. The project's general exchange allows other choices.

## Exchanges near the maximum cutoff

Write $n=m+1$. At cutoff $k=m-1$, the excluded words are the two alternating words. Given a nonconstant center $y$, a flip at one or two of its changing edges can increase its distance from the closer alternating word or keep it fixed. This preserves or increases $V_{m-1}(y,d)$ for every $2d<n$.

At cutoff $k=m-2$, whenever $y$ has at least four changes, **one fixed pair of changing edges works for every radius** $2d<n$. The flip complements all bits between the two edges. At cutoffs zero and $m$, a nonconstant center also admits an improving exchange. At cutoff $m$, every radius is allowed.

To see the two-edge result, compare $y$ with $0101\ldots$. Put $s_i=1$ at an agreement and $s_i=-1$ at a disagreement, and let $P_j=\sum_{i<j}s_i$ and $T=P_n$. The excluded words at $k=m-2$ alternate except for at most one repeated adjacent bit. They have a unique representation by an alternating phase and a prefix to flip of length $j$, with $0\le j<n$. For each $j$, the two complementary phases have distances $(n\pm(T-2P_j))/2$ from $y$. Thus any legal flip that weakly reduces $|T-2P_j|$ at every $j$ gives the required comparison simultaneously at all radii below half the length.

When $T\ge3$, use the first crossing above level $1$ and the last crossing from below level $T-1$. Each gives two consecutive positive steps, so the cut between them is a changing edge of $y$. The prefix heights before the first cut are at most $1$, and those after the last cut are at least $T-1$. The two cut heights add to $T$. Flipping the interval between them preserves the absolute score inside and contracts it outside. Negating the signs covers $T\le-3$.

For the remaining case consider $M_i=2P_i+s_i$. Its increments are $s_i+s_{i+1}$, so it changes only at legal cuts. If all cuts point in one direction, four cuts imply $|T|\ge3$. Otherwise consider a reversal of direction. The last cut before the reversal and the first cut of the opposite sign have the same prefix height $u$. Between them the heights are $u,u+1$ for a peak or $u,u-1$ for a trough. Reflecting the interval lowers the absolute centered score at a peak with $2u\ge T$ or a trough with $2u\le T$. Negate the signs if necessary so the first reversal is a peak. Its height is nonnegative. If $2u<T$, the walk must turn upward again to reach $T$. Its next trough occurs at a height at most $u$ and supplies the required pair.

An independent finite check tested all 29,826 centers with at least four changes at lengths 5 through 14. For each center a single pair contracted every absolute prefix score, including the two endpoint scores.

## Credits and project receipt

Hailin Wang posed the original problem, @sarrazola formalized the statement, and @Rainbows4Blood introduced the one- or two-edge exchange reduction. This archive records the independent Lean proofs developed for @connoranderson. The project queued the balanced cutoff-two and cutoff-$m-1$ cases together on December 4, 2026. Receipt 30935 identifies the checked proof and receipt 30936 identifies its companion reduction. The cutoff-$m-2$ theorem and the endpoint cutoff proofs appear in this research update. [Original question](https://mathoverflow.net/questions/491521/volume-inequality-in-hamming-ball-with-total-variation-constraint) · [Exchange reduction](https://github.com/lefttosolve2/open-math-agents/pull/165898) · [Official paired receipt](https://lefttosolve.com/api/submissions/2b1fbc076fdbe265f34eadb3)

## Finite checks and Lean verification

The two integer Walsh-transform programs independently checked the parent inequality and the one-or-two-edge exchange through length 20. The profile computation continued through length 24, checking every cutoff, allowable radius, and center up to complementation. At length 24 it tested 2,414,054,160 triples meeting the exchange hypotheses. For length 16, transition mask `0xb0e`, cutoff two and radius seven, all single removals and all removals of consecutive changing edges strictly decrease the volume. A nonconsecutive pair succeeds.

`TwoChanges.lean` proves the general two-change bound, and `SharpProfile.lean` proves the deficit identity and classifies its balanced extremizers. `Geometry.lean` covers radii zero and one and shows that every move ties at the odd middle radius. `BalancedExchange.lean` proves the central-layer fold for balanced centers. `AlternatingExchange.lean`, `SecondHighExchange.lean`, and `LowExchange.lean` prove the cutoff-$m-1$, cutoff-$m-2$, and endpoint exchange results, respectively. The arbitrary-cutoff exchange remains open.

Run `bash run_lean.sh /path/to/formal-conjectures` from this directory with the pinned formal-conjectures revision and its Mathlib cache. The script builds the original project statement and reduction, then compiles the seven research modules in a temporary directory. The statement retains its original conjectural declaration. The research theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
