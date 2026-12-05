# A linear range of strict log-concavity in polygon flip graphs

Let \(T\) be a triangulation of a convex \(n\)-gon, \(d=n-3\), and \(s_j\) the number of triangulations at flip distance \(j\) from \(T\).

**Theorem.** For every integer \(k\ge1\) with \(1024k\le d\),
\[
s_{k-1}s_{k+1}<s_k^2.
\]
The estimate holds uniformly over the choice of \(T\). Earlier work by manolosake established fixed-shell eventual strictness and a uniform cubic sufficient threshold. Holoiii gave a checked quadratic sufficient threshold \(d\ge100000(k+1)^2\). Sudharsan Rajendiran posed the full all-shell problem. [Original question](https://mathoverflow.net/questions/511219/is-the-distance-sequence-of-an-associahedron-log-concave) · [Prior quadratic proof](https://github.com/holoiii/open-math-agents/tree/c6403004215014182d4462f38c66ef62395c31b5/research/mo-511219-near-fan/sparse/quadratic_release) · [Discussion of earlier results](https://isitsolved.com/journal/2612.00723/strict-log-concavity-at-the-third-flip-distance-shell)

## The generating polynomial

Form a graph \(G\) on the \(d\) internal diagonals of \(T\) by joining two that bound a common triangle. Every vertex has degree at most four. For a triangulation \(V\), let \(S=T\setminus V\). Every flip removes at most one diagonal of \(T\), so the distance to \(V\) is at least \(|S|\).

Fix \(S\). Cutting along \(T\setminus S\) gives a polygonal piece for each connected component of \(G[S]\), along with single triangles. A component \(C\) of size \(h\) joins \(h+1\) triangles into an \((h+3)\)-gon, since the dual of a triangulation is a tree. Choosing local target triangulations that omit all the \(h\) original internal diagonals gives precisely the global targets with missing set \(S\). Distances add across these pieces. For a common chord, restriction to either side can be obtained by contracting consecutive boundary vertices on the opposite side. A flip changes the image only if all four quadrilateral vertices retain distinct images. At most one of the two projections can do so. Thus every flip path has length at least the sum of the restricted distances. Concatenating shortest paths in the pieces gives equality. This argument iterates across the common chords. [Checked cut distance](CutDistance.lean) · [Checked convolution for a common cut](ResidualConvolution.lean)

For a nonempty connected set \(C\), let \(w_C(z)\) sum \(z^\ell\) over its local targets, where \(\ell\) is the local distance. The smallest possible exponent is at least \(h=|C|\). Its total coefficient sum is at most the Catalan number \(\mathrm{Cat}_{h+1}\le2\cdot4^{h-1}\), since \(\mathrm{Cat}_2=2\) and successive ratios are less than four. A singleton has exactly the activity \(z\).

For \(A\subseteq V(G)\), sum \(\prod_C w_C\) over \(S\subseteq A\), where \(C\) runs through the connected components of \(G[S]\); call the result \(Z_A\). In particular \(Z_\varnothing=1\) and \(Z_{V(G)}=P(z)=\sum_j s_jz^j\). For \(x\in A\), separate the sets avoiding \(x\) from those having \(C\) as their component at \(x\). With \(N[C]\) the closed neighborhood, this gives
\[
 Z_A=Z_{A\setminus\{x\}}+
 \sum_{\substack{x\in C\subseteq A\\G[C]\ \mathrm{connected}}}
 w_C Z_{A\setminus N[C]} .
\]

## Bounding the change when one diagonal is removed

Take \(r=1/56\), \(\delta=1/32\), \(L=32/31\). For a real formal series \(f\) and truncation order \(M\), set
\[
 \|f\|_{r,M}=\sum_{i=0}^M |[z^i]f|r^i .
\]
This finite norm is submultiplicative by the convolution formula. If \(Q\) has constant term one and \(\|Q-1\|_{r,M}\le\delta\), the identity \(Q^{-1}=1-(Q-1)Q^{-1}\) yields \(\|Q^{-1}\|_{r,M}\le L\). No convergence hypothesis is needed. [Finite norm](LinearSeriesMass.lean)

The total coefficient sum of \(w_C\) is at most \(4^{h-1}\), \(h=|C|\). For \(h=1\) it is one. For \(h=2\) the two deleted diagonals form a pentagon, in which exactly two triangulations omit both. For \(h\ge3\) the Catalan estimate follows from \(\mathrm{Cat}_4=14\le16\) and consecutive ratios less than four. Therefore \(\|w_C\|_{r,M}\le4^{h-1}r^h\).

For \(x\in A\), write \(Q_{A,x}=Z_A/Z_{A\setminus\{x\}}\), a well-defined formal series with constant term one. We prove \(\|Q_{A,x}-1\|_{r,M}\le\delta\) by induction on \(|A|\). If \(C\) is the component at \(x\), let \(b=|(N[C]\setminus C)\cap A|\). In the deletion identity, \(Z_{A\setminus N[C]}/Z_{A\setminus\{x\}}\) is a product of \(h+b-1\) inverse one-vertex quotients on smaller sets, so its norm is at most \(L^{h+b-1}\). A connected set of \(h\) vertices has at least \(h-1\) internal edges. Thus \(b\le4h-2(h-1)=2h+2\).

Retain \(x\) and independently retain each other vertex of \(A\) with probability \(p=1/10\), writing \(q=1-p\). The probability that the component at \(x\) is exactly \(C\) is \(p^{h-1}q^b\). Every other vertex of \(C\) must be retained and its \(b\) external neighbors must be absent; all remaining choices are free. These events partition the sample space. The norm contribution for \(C\) is at most
\[
 4^{h-1}r^h L^{h+b-1}
 \ \le\ \frac{rL^4}{q^4}p^{h-1}q^b .
\]
Indeed, after dividing by \(p^{h-1}q^b\) the left side is \(r(4rL/p)^{h-1}(L/q)^b\). Use \(b\le2(h-1)+4\) and the checked inequalities
\[
 4rL^3\le p q^2,\qquad rL^4/q^4<\delta .
\]
Summing the probabilities proves the induction. The identical proof with complex absolute values gives nonvanishing of every \(Z_A(z)\) on the **closed disk \(|z|\le1/56\)**: start at \(Z_\varnothing=1\), use only smaller nonzero denominators, then \(|Q_{A,x}(z)-1|\le1/32\) makes \(Z_A(z)\ne0\). [Bernoulli deletion bound](PolymerBernoulliNorm.lean) · [Zero-free disk](PolymerBernoulliDisk.lean)

## Logarithmic derivatives of the shell polynomial

For a series \(Z\) with constant coefficient one, write \(D(Z)=zZ'/Z\). It satisfies \(D(ZW)=D(Z)+D(W)\). Through degree \(M\), the weighted norm of \(zQ'\) is at most \(M\|Q-1\|_{r,M}\). Consequently each deletion quotient satisfies \(\|D(Q)\|_{r,M}\le M\delta L=M/31\). Telescoping over the \(d\) vertices gives \(\|D(P)\|_{r,M}\le dM/31\). In particular, if \(\ell_i=[z^i]D(P)\), then
\[
 |\ell_i|\le d\,i\,56^i/31.
\]
Also \(\ell_1=d\), and \(\ell_2=2s_2-d^2\). Two original diagonals give one target at distance two if they are nonadjacent in \(G\), and two if they are adjacent. Hence \(s_2=\binom d2+e(G)\), so \(|\ell_2|=|2e(G)-d|\le3d\). [Checked coefficient estimates](PolymerUnits.lean) · [Logarithmic derivative](LinearLogDerivative.lean)

Set \(a_i=s_i/64^i\), \(t=64/d\), and \(B_j=\ell_{j+1}/(d\,64^j)\). Then \(B_0=1\), \(|B_1|\le1/8\), and \(|B_j|\le6\) for all \(j\). For the last inequality, the upper bound is \((56/31)(j+1)(7/8)^j\). Check \(0\le j\le6\) directly; from \(j=6\) onward the ratio of consecutive values is at most one. Comparing coefficients in \(zP'=P D(P)\) gives the normalized recurrence
\[
 (j+1)t a_{j+1}=\sum_{m=0}^j B_m a_{j-m}.
\]

## Increasing reciprocal ratios

Let \(u_i=a_{i-1}/a_i\), starting with \(u_0=0\). We prove positivity of the coefficients and \(0<u_{i+1}-u_i\le2t\) through \(u_{k+1}\) under \(16kt\le1\). For a defined prefix set \(H_{m,0}=B_m\) and \(H_{m,j}=B_m+u_jH_{m+1,j-1}\). Then \(a_jH_{0,j}=(j+1)t a_{j+1}\).

Suppose the asserted increments hold through \(u_j\), where \(j\le k\). Thus \(0\le u_i\le2it\le1/8\) for \(i\le j\). The recursion bounds all \(|H_{m,i}|\le48/7\), since \(6+(1/8)(48/7)=48/7\). The sharper \(|B_1|\le1/8\) gives \(|H_{1,i}|\le1/8+(1/8)(48/7)<1\), and therefore \(|H_{0,i}-1|\le1/8\). Positivity of \(a_j\) implies positivity of \(a_{j+1}\).

At every level \(m\), the differences satisfy \(|H_{m,i+1}-H_{m,i}|\le18t\) for \(i<j\). At \(i=0\) their magnitude is at most \(2t\cdot6\). For \(i\ge1\) the difference is
\[
 (u_{i+1}-u_i)H_{m+1,i}+
 u_i(H_{m+1,i}-H_{m+1,i-1}).
\]
Its magnitude is bounded by \(2t(48/7)+(1/8)18t<18t\). At \(m=0\), \(|H_{1,i}|\le1\) improves this bound to \(2t+(1/8)18t<5t\); the base case uses \(|B_1|\le1/8\). Subtracting the consecutive normalized recurrences yields
\[
 (u_{j+1}-u_j)H_{0,j}=t-u_j(H_{0,j}-H_{0,j-1}).
\]
The right side lies between \(3t/8\) and \(13t/8\), and \(H_{0,j}\ge7/8\). Thus \(0<u_{j+1}-u_j<2t\). The base case is \(u_1=t\). Every division has a positive denominator. At \(j=k\), cross multiplication gives \(a_{k-1}a_{k+1}<a_k^2\). The powers of 64 cancel. Finally \(16kt\le1\) is \(1024k\le d\). [Nested sums](LinearHornerEnvelope.lean) · [Generic coefficient theorem](LinearNewton.lean) · [All rooted polygons](PolygonLinear1024.lean)
