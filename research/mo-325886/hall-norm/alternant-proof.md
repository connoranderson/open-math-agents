# Schur coefficients of the quadratic power-sum exponential

Let \(\widehat\Lambda_{\mathbb Q}=\prod_{n\ge0}\Lambda^n_{\mathbb Q}\) denote the degree completion of the symmetric functions, with \(\deg p_n=n\). Define
\[
 \tau=\exp\!\left(-\frac12\sum_{n\ge1}\frac{p_n^2}{n}\right)
      =\sum_\lambda c_\lambda s_\lambda .
\]
Let \(S(z)=(1-z^2)^{1/2}\) be the formal square root with \(S(0)=1\). Define the regular formal series
\[
 D(x,y)=\frac{1}{x-y}
   \left(\frac{S(x)S(y)}{1-xy}-1\right).
\]
The expression in parentheses vanishes under \(y=x\), so it is divisible by \(x-y\) in \(\mathbb Q[[x,y]]\).

**Claim.** If \(\lambda=(\alpha_1,\ldots,\alpha_d\mid\beta_1,\ldots,\beta_d)\) in Frobenius coordinates, with both lists strictly decreasing, then
\[
 c_\lambda=\det_{1\le i,j\le d}
 \left((-1)^{\beta_j}[x^{\alpha_i}y^{\beta_j}]D(x,y)\right).
\]
The empty determinant is \(c_\varnothing=1\).

## The ordinary alternant

For \(X=(x_1,\ldots,x_N)\), direct expansion of the formal logarithm gives
\[
 \tau(X)=\prod_{i=1}^NS(x_i)\prod_{i<j}(1-x_ix_j).
\]
Write \(\Delta(X)=\prod_{i<j}(x_j-x_i)\) and, for \(0\le j<N\), put
\[
 f_j(z)=S(z)\,z^j(1+z^2)^{N-1-j}.
\]
Then \(\det[f_j(x_i)]_{i,j}=\Delta(X)\tau(X)\). Indeed, for any pairs \((a_i,b_i)\) the homogeneous Vandermonde determinant with columns \(a_i^j b_i^{N-1-j}\) equals \(\prod_{i<k}(a_kb_i-a_ib_k)\). This follows from ordinary Vandermonde after dividing by \(b_i^{N-1}\), then by polynomial identity for arbitrary \(b_i\). Here \(a_i=x_i,\ b_i=1+x_i^2\), so each factor is \((x_k-x_i)(1-x_ix_k)\). Factoring \(S(x_i)\) out of each row completes the identity, including its sign.

Let \(M_{k,j}=[z^k]f_j(z)\) for \(k\ge0,\ 0\le j<N\). Its first \(N\) rows form a unit lower-triangular matrix \(P\), because \(f_j=z^j+O(z^{j+1})\). Set \(U=MP^{-1}\). Its top \(N\) rows are the identity and right multiplication by \(P^{-1}\) preserves every maximal minor.

For a partition of length at most \(N\), pad by zeros and let \(K_\lambda\) be the increasing list
\[
 K_\lambda=(\lambda_N,\lambda_{N-1}+1,\ldots,\lambda_1+N-1).
\]
Cauchy–Binet applied to \((x_i^k)_{i,k}M\), followed by the ordinary Schur bialternant, gives
\[
  \Delta(X)\tau(X)
   =\sum_{\ell(\lambda)\le N}
          \det[x_i^{(K_\lambda)_j}]_{i,j}\det U_{K_\lambda,:}
   =\Delta(X)\sum_{\ell(\lambda)\le N}s_\lambda(X)\det U_{K_\lambda,:}.
\]
This use of Cauchy–Binet is finite in each degree. A term with row set \(K\) has alternant degree \(\sum_{k\in K}k\), and that degree minus \(\binom{N}{2}\) is \(|\lambda|\). Cancellation of \(\Delta\) is valid in the integral domain of formal series. The finite-variable Schur functions are linearly independent, and specialization from \(\widehat\Lambda\) kills only the Schur functions of length greater than \(N\). Thus \(\det U_{K_\lambda,:}=c_\lambda\).

## Pivot rows and signs

The rows added to \(\{0,\ldots,N-1\}\) in \(K_\lambda\) are \(N+\alpha_i\). The holes are \(m_i=N-1-\beta_i\), in increasing order. To see that these are exactly the holes, equality of an occupied row \(N-i+\lambda_i\) with \(m_j=N-1-\lambda'_j+j\) would imply \(\lambda_i+\lambda'_j=i+j-1\). If \((i,j)\) belongs to \(\lambda\), the left side is at least \(i+j\). If it does not, it is at most \(i+j-2\). There are \(d\) distinct such holes, as many as the rows added.

Expand the determinant along the remaining identity rows. Moving the \(d\) slots \(m_i\) to the end crosses \(\sum_i\beta_i-\binom d2\) retained rows. The added rows occur in increasing numerical order, the reverse of the decreasing order of the \(\alpha_i\). Reversing them costs another \(\binom d2\) transpositions. Consequently
\[
 c_\lambda=(-1)^{\sum_i\beta_i}
       \det[U_{N+\alpha_i,\,N-1-\beta_j}]_{i,j=1}^d.
\]
In the one-row-replacement case \(c_{(a\mid b)}=(-1)^b U_{N+a,N-1-b}\). Taking one factor \((-1)^{\beta_j}\) from each column yields the coefficient-level Giambelli identity \(c_\lambda=\det[c_{(\alpha_i\mid\beta_j)}]\). All hooks on the right have length at most \(N\).

## The hook values

Specialize \(p_n\mapsto x^n-y^n\). The complete and elementary generating series become
\[
 H(u)=\frac{1-yu}{1-xu},\qquad E(v)=\frac{1+xv}{1+yv}.
\]
In particular \(h_r=(x-y)x^{r-1}\) for \(r\ge1\). If \(\lambda_2\ge2\), the first two rows in Jacobi–Trudi have only positive subscripts, so the first is \(x^{\lambda_1-\lambda_2+1}\) times the second. Such Schur functions vanish. For the hooks use
\[
 (u+v)\sum_{a,b\ge0}s_{(a\mid b)}u^av^b=H(u)E(v)-1 .
\]
This is the generating form of the Pieri rule \(h_i e_j=s_{(i-1\mid j)}+s_{(i\mid j-1)}\) for \(i,j>0\), with the usual one-row and one-column terms on the axes. Substituting the displayed \(H,E\) gives
\[
 s_{(a\mid b)}[x-y]=(x-y)x^a(-y)^b.
\]
The exponential defining \(\tau\) specializes to \(S(x)S(y)/(1-xy)\). Therefore
\[
 D(x,y)=\sum_{a,b\ge0}c_{(a\mid b)} x^a(-y)^b.
\]
Coefficient extraction and the pivot-row formula prove the claim. In particular \(D(x,y)=-\tfrac12(x-y)+O((x,y)^3)\), which gives \(c_{(1\mid0)}=c_{(0\mid1)}=-\tfrac12\).

## Parity and the squared minor

Suppose the hook array has \(c_{(2i\mid 2j+1)}=X_{ij}\), \(c_{(2i+1\mid 2j)}=X_{ji}\), with all same-parity entries zero. Use zero-based indices for \(X\). Write the even and odd arms as \(2A_e\) and \(2A_o+1\), and the even and odd legs as \(2B_e\) and \(2B_o+1\), where all four sets lie in the nonnegative integers. The square Frobenius minor has a nonzero permutation monomial only if \(|A_e|=|B_o|\) and \(|B_e|=|A_o|\). In that case, arrange arms with the evens first and legs with the odds first. The reordered determinant is block diagonal, with blocks \(X_{A_e,B_o}\) and \(X_{B_e,A_o}^{\mathsf T}\). The permutation signs disappear on squaring, and hence
\[
 c_\lambda^2=\det(X_{A_e,B_o})^2\det(X_{B_e,A_o})^2.
\]
The valid Frobenius coordinates are in bijection with **ordered** pairs of square minors \(P=(A_e,B_o)\), \(Q=(B_e,A_o)\). The inverse recovers the four parity subsets and orders arms and legs decreasingly. No disjointness condition is needed between the index sets of \(P\) and \(Q\).

For a minor \(P=(S,T)\) put \(d(P)=|S|+\sum S+\sum T\). A diagram with diagonal length \(d\) has \(|\lambda|=d+\sum\alpha+\sum\beta\). Here the total number of odd arms and odd legs is \(d\), so \(|\lambda|=2(d(P)+d(Q))\). If each \(X_{ij}\) carries the monomial \(q^{i+j+1}\), every term in its \(P\)-minor has the same power \(q^{d(P)}\). This accounts for the change of grading when the remaining sum splits into two independent copies.

`HuchtIndices.lean` implements the bijection and degree formula. `HuchtParity.lean` proves the zero and block determinant identities over a commutative ring. `HuchtMinor.lean` applies those facts to canonically ordered finite row and column sets.

## References and formal scope

The bialternant, stability and Jacobi–Trudi formulas are in Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §3, equations (3.1)–(3.4). The elementary Pieri rule is in Chapter I, §5. A more general determinantal criterion for coefficient-level Giambelli is Proposition 2.2 of Borodin, Olshanski and Strahov. The pivot argument above gives the result directly in this example. [Macdonald](https://academic.oup.com/book/52932) · [Borodin–Olshanski–Strahov, Proposition 2.2](https://arxiv.org/pdf/math-ph/0505021#page=12)

The Lean modules `HuchtAlternant` and `HuchtHook` prove the homogeneous Joukowski alternant over every commutative ring, the one-row replacement formula, the multirow determinant in normalized pivot coordinates, the vanishing of every nonhook Jacobi–Trudi determinant, and the value of every hook determinant. For the last identity the implementation subtracts $x$ times each preceding column from the current column, working from right to left. The resulting lower triangular matrix has first diagonal entry $(x-y)x^a$ and remaining diagonal entries $-y$. The Cauchy–Binet coefficient extraction and the Frobenius reordering are the written steps above.
