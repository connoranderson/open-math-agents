# Hucht’s Cauchy determinant from a Schur-function norm

For every real \(0<q<1\) the leading truncations of Alfred Hucht’s matrix satisfy
\[
 \lim_{M\to\infty}\det(I+X_M(q)^{\mathsf T}X_M(q))
       =\prod_{m\ge1}(1-q^{2m})^{-1/4}.
\]
This proves identity (1) in the 2019 question. The argument computes formal power series first and justifies evaluation and the limit in the last step. [Hucht’s question](https://mathoverflow.net/questions/325886) · [Hucht, *The square lattice Ising model on the rectangle II*, §V.A](https://arxiv.org/abs/1701.08722)

The first complete Lean proof merged by the project is due to `tmarkovich`. It uses universal orthogonal characters and Mehler’s formula. The following Hall-norm derivation independently solves the project’s scalar step. [Earlier merged proof](https://github.com/lefttosolve2/open-math-agents/pull/168974) · [Checked scalar proof](https://lefttosolve.com/api/submissions/49a266c42c19498d9c11d442)

## The finite minors

Use zero-based indices and set
\[
 b_i=\binom{2i}{i}4^{-i},\qquad u_i=i+\tfrac14,\quad v_j=j+\tfrac34,\qquad
 A_{ij}=\frac{b_i u_i (2j+1)b_j}{u_i^2-v_j^2}.
\]
The half-integer gamma recurrence gives \(X_M(q)_{ij}=A_{ij}q^{i+j+1}\) for \(0\le i,j<M\). For finite increasing index sets \(I,J\) of common size \(k\), write \(D(I,J)=k+\sum_{i\in I}i+\sum_{j\in J}j\). Define
\[
 F(T)=\sum_{|I|=|J|}\det(A_{I,J})^2 T^{D(I,J)} .
\]
The empty pair contributes 1. Every coefficient is a finite sum. Cauchy–Binet applied to the principal minors of \(X_M^{\mathsf T}X_M\) gives exactly the same sum at \(T=q^2\) restricted to \(I,J\subseteq\{0,\ldots,M-1\}\). By the Cauchy double alternant the squared determinants are the explicit rational Vandermonde weights in the project’s scalar statement. The two quarter-integer sequences have disjoint squares, so every denominator is nonzero.

## A Hall norm with two evaluations

Work over the rationals in the degree completion of the ring of symmetric functions. Take the usual Hall scalar product, with Schur functions orthonormal and power sums orthogonal of squared norm \(z_\mu=\prod_m m^{r_m}r_m!\) for a partition with \(r_m\) parts equal to \(m\). Define the coefficients \(c_\lambda\) by
\[
 \tau(p)=\exp\!\left(-\frac12\sum_{m\ge1}\frac{p_m^2}{m}\right)=\sum_\lambda c_\lambda s_\lambda.
\]
In degree \(n\) this is a finite-dimensional calculation. A nonzero power-sum coefficient has \(2r_m\) copies of each \(m\) and is \(\prod_m(-1)^{r_m}/((2m)^{r_m}r_m!)\). Multiplying its square by \(z_\mu\) and using the binomial series gives
\[
 \sum_\lambda c_\lambda^2 q^{|\lambda|}
 =\prod_{m\ge1}\sum_{r\ge0}\frac{\binom{2r}{r}}{4^r}q^{2mr}
 =\prod_{m\ge1}(1-q^{2m})^{-1/2}. \tag{1}
\]
The standard Hall product and bialternant conventions appear in Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §§3–4. [Macdonald](https://academic.oup.com/book/52932)

## Frobenius coordinates

Write \(S(z)=\sqrt{1-z^2}\) with constant coefficient 1 and define
\[
 K(s,t)=\frac{S(s)S(t)/(1-st)-1}{s-t}.
\]
The numerator vanishes on the diagonal, making the quotient a regular formal series. For the decreasing Frobenius arms and legs of \(\lambda=(\alpha_1,\ldots,\alpha_d\mid\beta_1,\ldots,\beta_d)\), one has
\[
 c_\lambda=\det\!\left[(-1)^{\beta_j}[s^{\alpha_i}t^{\beta_j}]K(s,t)\right]_{i,j=1}^d . \tag{2}
\]

Here is the finite determinant argument. In \(N\) ordinary variables, \(\tau(X)=\prod_i S(x_i)\prod_{i<j}(1-x_ix_j)\). Its product with \(\Delta(X)=\prod_{i<j}(x_j-x_i)\) is the alternant with columns \(f_j(z)=S(z)z^j(1+z^2)^{N-1-j}\) for \(0\le j<N\). This follows by homogeneous Vandermonde with \(a_i=x_i,\ b_i=1+x_i^2\), since \(a_jb_i-a_ib_j=(x_j-x_i)(1-x_ix_j)\). The first \(N\) rows of the coefficient matrix \(M_{k,j}=[z^k]f_j\) form a unit lower triangular matrix \(P\). Set \(U=MP^{-1}\). Cauchy–Binet and the Schur bialternant express \(c_\lambda\) as the minor of \(U\) on the increasing row set \(\{\lambda_i+N-i:1\le i\le N\}\), with \(N\) at least the length of \(\lambda\). Only finitely many rows occur in any fixed degree.

This row set replaces the pivot rows \(N-1-\beta_j\) by \(N+\alpha_i\). Expanding along the unaffected identity rows and reversing the order of the new rows produces the sign \((-1)^{\sum_j\beta_j}\). Thus the minor is the determinant of the one-hook coefficients \(c_{(a\mid b)}=(-1)^bU_{N+a,N-1-b}\). To compute them put \(p_m=s^m-t^m\). The complete generating function becomes \((1-tu)/(1-su)\). The first two Jacobi–Trudi rows are proportional for any nonhook, and each hook specializes to \((s-t)s^a(-t)^b\). Under the same specialization \(\tau\) becomes \(S(s)S(t)/(1-st)\). Comparing coefficients after subtracting the empty partition and dividing by \(s-t\) proves (2). [Detailed alternant and sign calculation](alternant-proof.md)

## The coefficients are Hucht’s matrix

The series \(K\) is skew under \(s\leftrightarrow t\) and odd under \((s,t)\mapsto(-s,-t)\). Hence it has only even–odd and odd–even coefficients. Put \(L_z=(z\partial_z)(z\partial_z+1)\). Applying the product rule, \(S(z)^2=1-z^2\), and \(S'(z)=-z/S(z)\) gives
\[
 (L_s-L_t)K(s,t)=
 -\frac{(s+t)(1+st)}{(1-s^2)^{3/2}(1-t^2)^{3/2}}. \tag{3}
\]
For a direct check in the fraction field, set \(N=S(s)S(t)/(1-st)-1\). In \(L_z=z^2\partial_z^2+2z\partial_z\), the terms from twice differentiating \((s-t)^{-1}\) cancel those from its first derivative in the linear part. The remaining expression is
\[
 \frac{s^2N_{ss}-t^2N_{tt}}{s-t}
 -\frac{2st(N_s+N_t)}{(s-t)^2}.
\]
Substitution of \(S'=-z/S,\ S''=-1/S^3\) and clearing denominators yields (3). The included formal-series proof also derives the same coefficients from the defining polynomial identity of \(K\), without differentiation of a quotient.

At degree \(s^{2i}t^{2j+1}\), the eigenvalue on the left of (3) is \(4(u_i^2-v_j^2)\). On the right the contribution is
\[
 -\left((2i+1)b_i+\mathbf1_{i>0}(2i-1)b_{i-1}\right)(2j+1)b_j
 =-(4i+1)b_i(2j+1)b_j.
\]
Here \([z^{2i}](1-z^2)^{-3/2}=(2i+1)b_i\) and \(2i b_i=(2i-1)b_{i-1}\) for \(i>0\). This proves \([s^{2i}t^{2j+1}]K=-A_{ij}\). Skew symmetry and the column sign in (2) show that the two opposite-parity blocks of the **hook coefficient matrix** are \(A\) and \(A^{\mathsf T}\).

## The two independent minor sums

Partition the arms and legs by parity. A surviving determinant must have as many even arms as odd legs and as many odd arms as even legs, because every nonzero permutation term pairs opposite parities. Write \(2I\) for the even arms, \(2J+1\) for the odd legs, \(2I'\) for the even legs and \(2J'+1\) for the odd arms. After independent row and column permutations the two square blocks are \(A_{I,J}\) and \((A_{I',J'})^{\mathsf T}\), up to the order of indices. Squaring removes both permutation signs. The Frobenius size formula gives
\[
 |\lambda|=d+\sum_i(\alpha_i+\beta_i)=2D(I,J)+2D(I',J').
\]
Conversely any ordered pair of equal-cardinality index-set pairs gives one partition by sorting the indicated arms and legs in decreasing order. Distinct parities prevent collisions within either list. The Frobenius correspondence includes the empty partition. Thus (2) gives
\[
 \sum_\lambda c_\lambda^2 q^{|\lambda|}=F(q^2)^2. \tag{4}
\]
Combining (1) and (4), taking the unique formal square root with constant 1, and replacing \(q^2\) by \(T\) proves
\[
 F(T)=\prod_{m\ge1}(1-T^m)^{-1/4}.
\]
Equivalently \(F(T)^4=\prod_{m\ge1}(1-T^m)^{-1}\). The coefficient of \(T^n\) on the latter right-hand side counts ordinary partitions of \(n\).

## Evaluation and the truncation limit

For real \(0<T<1\), \(\sum_m-\log(1-T^m)\le\sum_m T^m/(1-T)<\infty\), so the product converges to a finite positive value. Expanding its positive binomial factors and applying monotone convergence identifies that value with the sum of the formal coefficients at \(T\). All squared minors are nonnegative. The leading truncations increase through every pair of finite index sets, and hence converge to \(F(q^2)\). This proves the stated matrix limit for every \(0<q<1\).

The project statement is credited to Sudharsan Rajendiran. The parent reduction by saphitv supplies the rational-minor formulation. The Hall-norm argument above addresses its scalar Euler-product leaf. A related physics construction of rectangular boundary states is given by Bondesan, Jacobsen and Saleur. [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-325886.lean) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-325886.R1.lean) · [Bondesan–Jacobsen–Saleur](https://arxiv.org/abs/1207.7005)
