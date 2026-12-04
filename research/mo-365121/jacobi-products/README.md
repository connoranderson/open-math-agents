# The two normalising factors in MathOverflow 365121

The odd identity as printed fails at the monomial \(q^2t^5z\). With the sign used in the subsequent paper, both normalising factors have explicit products for general \(t\). [Original question](https://mathoverflow.net/questions/365121) · [Balázs, Fretwell and Jay, Proposition 3.6 and Theorem 1.1](https://doi.org/10.1007/s40687-022-00342-2)

## The printed coefficient

In the odd phase the ground configuration is \((1,0,1,0,\ldots)\). Replace its first two entries by \(0,1\). This configuration has no consecutive zeroes. Its energy relative to the ground is \(-1+2=1\). The printed exponent of \(t\) counts both changes positively and equals four. The \(m=0\) term of the odd identity multiplies this contribution by \(2tqz\).

On the product side five powers of \(t\) require five distinct single slots. In increasing order the available slot energies start \(0,1,1,2,2\). Five slots already cost at least six, so the coefficient at energy two vanishes. On the sum side every coefficient is nonnegative, and the exhibited configuration contributes two. This disproves the pair of identities as printed.

The Lean statement formulates the two identities coefficient by coefficient. The disproof uses charge one, energy two and five single marks. The exact enumeration also gives the left coefficient as precisely two.

## Products for the published weight

The paper subtracts the number of vacant ground-state ones in its exponent of \(t\). For this convention let \(P(q)=\prod_{n\ge1}(1-q^n)\) and set \(C(s)=1+(t^2-2)s+s^2\). Then
\[
 S_{\rm even}(q,t)=\frac{\prod_{n\ge1}(1-q^{2n})C(q^{2n-1})}{P(q)^2},
 \qquad
 S_{\rm odd}(q,t)=\frac{\prod_{n\ge1}(1-q^{2n})C(q^{2n})}{P(q)^2}.
\]
These formulas hold throughout the paper's range \(0<q<1,\ t\ge1\), and answer its question about products for the unspecialised normalising factors. [Published definitions and product question](https://doi.org/10.1007/s40687-022-00342-2)

Choose a nonzero complex root of \(r^2-tr+1=0\), so \(r+r^{-1}=t\). Write \(F(z)\) for the positive-sign product on the right in Theorem 1.1. Factoring \(1+tu+u^2=(1+ru)(1+r^{-1}u)\) and applying the Jacobi triple product to each pair gives
\[
 P(q)^2F(z)=\sum_{a,b\in\mathbb Z}z^{a+b}r^{a-b}
              q^{(a(a+1)+b(b+1))/2}.
\]
The bilateral series converge absolutely on every compact annulus in \(z\), so coefficients can be regrouped. The sign-changed product is \(F(-z)\). Theorem 1.1 therefore gives \([z^0]F=S_{\rm even}\) and \([z^1]F=tqS_{\rm odd}\).

At charge zero put \(b=-a\). A second application of the triple product yields
\[
 P(q)^2S_{\rm even}=\sum_a r^{2a}q^{a^2}
 =\prod_{n\ge1}(1-q^{2n})(1+r^2q^{2n-1})(1+r^{-2}q^{2n-1}).
\]
At charge one put \(b=1-a\). The same identity gives
\[
 P(q)^2tS_{\rm odd}
 =r^{-1}\sum_a r^{2a}q^{a(a-1)}
 =r^{-1}(1+r^2)\prod_{n\ge1}(1-q^{2n})(1+r^2q^{2n})(1+r^{-2}q^{2n}).
\]
The isolated factor comes from the index-zero term after shifting an index. Since \(r^{-1}(1+r^2)=t\) and \(r^2+r^{-2}=t^2-2\), the two formulas give the asserted products.

## Independent coefficient check

For either ground state \(b_i\), let \(h_i=\sum_{j\ge i}(w_j-b_j)\). The sum is finite. Since \(b_i+b_{i+1}=1\) and \(w_i+w_{i+1}\ge1\), the tails satisfy \(h_i\ge h_{i+2}\). Eventually they vanish, so all are nonnegative. Summation by parts gives energy \(E=\sum_i h_i\). If \(h_i>0\), every earlier tail of the same parity is positive and \(i\le2E\). Thus a coefficient through degree \(N\) can be computed using only the first \(2N\) positions.

The Python check reconstructs each configuration from \(w_i=b_i+h_i-h_{i+1}\) and independently multiplies the proposed products over the integers. Run the following command to compare every power of \(t\) through \(q^{72}\) for both phases and check the printed counterexample.

~~~sh
python3 check_products.py 72
~~~

The all-degree product argument uses Theorem 1.1 and the Jacobi triple product. The kernel certificate covers the disproof under the printed sign convention.
