# Strict Erdős–Straus representations with a prescribed first denominator

Fix a positive odd integer \(d\), a modulus \(M\) divisible by four, and a reduced residue \(b\bmod M\) with \(b\equiv-d\bmod4\). For every prime \(p\equiv b\bmod M\), put \(x=(p+d)/4\) and \(m=px\). Let \(N_d(p)\) be the number of strict representations
\[
        {4\over p}={1\over x}+{1\over y}+{1\over z},\qquad x<y<z.
\]
With \(d,M,b\) fixed, on a set of primes of relative density one in this progression,
\[
        N_d(p)=(1+o(1))\,{\tau(m^2)\over 2\varphi(d)}.
\]
Here \(\tau\) counts positive divisors. More precisely, if \(p\) is sampled uniformly from these primes up to \(X\) and \(L=\log\log X\), then
\[
        {\log(1+N_d(p))-(\log3)L\over(\log3)\sqrt L}
               \ \Longrightarrow\ \mathcal N(0,1).
\]
Both conclusions also hold simultaneously in the sense of relative-density-one normal order for any fixed finite family of compatible displacements. The Gaussian statement above is one-dimensional.

Every strict representation has \(x>p/4\). For odd primes the smallest integer allowed by that inequality is \((p+1)/4\) if \(p\equiv3\bmod4\), and \((p+3)/4\) if \(p\equiv1\bmod4\). Combining these two residue classes proves the Gaussian law with this prescribed smallest integer across all primes. In particular, on a set of primes of relative density one the equation already has \((\log p)^{\log3+o(1)}\) distinct increasing triples with that first denominator. Individual primes can have no such triple. For instance \(p=73\) has smallest candidate \(x=19\), and every divisor of \((73\cdot19)^2\) is \(1\bmod3\).

Huang and Vaughan proved the same Gaussian constants for binary Egyptian fractions with a denominator ranging over the positive integers. The denominator here is restricted to \(p(p+d)/4\). Elsholtz and Tao used the displacement \(d=3\) in the proof of their lower bound with exponent \((\log3)/2\) for almost all primes. The argument below counts all admissible complementary divisors and uses the distribution of prime factors of a shifted prime. Elsholtz and Planitzer give further results for counts with unrestricted first denominators. [Huang and Vaughan](https://arxiv.org/abs/1109.2274) · [Elsholtz and Tao, Theorem 1.8 and Section 6](https://arxiv.org/pdf/1107.1010) · [Elsholtz and Planitzer](https://arxiv.org/abs/1805.02945)

## Divisor pairs

Remove the finitely many primes \(p\le d+3\). Then \(p\nmid d\), \((m,d)=1\), \(p\nmid x\), and \(p>d\). Subtracting \(1/x\) leaves \(d/m\). A positive solution of \(d/m=1/y+1/z\) gives positive divisors
\[
    u=dy-m,\qquad v=dz-m,\qquad uv=m^2,\qquad u\equiv v\equiv-m\bmod d.
\]
Conversely, those conditions give \(y=(m+u)/d\) and \(z=(m+v)/d\), and \(y>m/d>x\). Since \(m\) is a unit mod \(d\), imposing the congruence on \(u\) imposes it also on \(v=m^2/u\). The involution exchanging \(u,v\) has one fixed point \(u=m\). This fixed point is admissible only for \(d=1\), since \(d\) is odd and coprime to \(m\). Thus
\[
   N_d(p)=\tfrac12\bigl(\#\{u\mid m^2:\ u\equiv-m\bmod d\}-\mathbf1_{d=1}\bigr).
\]

For \(d=3\) and \(p>3\), we have \(m\equiv1\bmod3\). Write \(T_+=\prod_{q^e\parallel m,\;q\equiv1\bmod3}(2e+1)\). The two characters modulo three give the exact count \(N_3(p)=(\tau(m^2)-T_+)/4\), because \(1-1+\cdots+1=1\) for a factor of even exponent in \(m^2\). In particular, for \(p\equiv1\bmod12\), a strict triple at \(x=(p+3)/4\) exists precisely when \(x\) has a prime divisor \(2\bmod3\). This is the equivalence in [Optimal.lean](Optimal.lean). The underlying general positive-factor bijection and its exact cardinality statement are in [DivisorPairs.lean](DivisorPairs.lean).

## Divisors in a prescribed residue

If \(\chi\) is a nonprincipal character modulo \(d\) and \(q^e\parallel m\), its normalized contribution to the divisor sum is
\[
    {1+\chi(q)+\cdots+\chi(q)^{2e}\over 2e+1}.
\]
When \(\chi(q)\ne1\), its absolute value is at most some \(\rho_d<1\), uniformly for \(e\ge1\). Indeed each finite average of distinct unit directions has absolute value strictly below one, and the geometric-sum bound is \(O_d(1/e)\). There are finitely many character values for fixed \(d\).

Choose one reduced class \(c\bmod d\) with \(\chi(c)\ne1\). The number of distinct primes \(q\mid x\), \(q\equiv c\bmod d\), tends to infinity in probability along the given prime progression. To see this, first fix a finite set \(S\) of primes in this class avoiding the prime factors of \(2dM\). For \(q\in S\) the conditions \(q\mid x\) are asymptotically independent, with probabilities \(1/(q-1)\), by the Chinese remainder theorem and the prime number theorem in fixed progressions. The sum of these probabilities over all such \(q\) diverges by Mertens' theorem in progressions. For any desired count and error probability, choose \(S\) with sufficiently large mean. The variance in the independent model is at most its mean, so Chebyshev's inequality gives the assertion after taking \(X\) large for that fixed \(S\).

It follows that each nonprincipal normalized divisor sum tends to zero in probability. Character orthogonality, applied to the exact count above, yields the asymptotic fraction \(1/\varphi(d)\) of admissible divisors. For \(d=1\) the diagonal term is negligible since the divisor count tends to infinity in probability by the next argument. Convergence in probability for these uniform prime samples gives the equivalent relative-density-one formulation by a diagonal choice of tolerances.

## Prime-factor fluctuations

Here are details of the shifted-prime Erdős–Kac argument used for \(\omega(x)\), the number of distinct prime factors. They also specify the uniformity needed for passing from all integers to the shifted-prime sample. The inputs are the classical Bombieri–Vinogradov theorem, Mertens' theorem for primes, and Brun–Titchmarsh. This is the sieve method of moments for additive functions. [Granville and Soundararajan, *Sieving and the Erdős–Kac theorem*](https://dms.umontreal.ca/~andrew/PDF/ErdosKac.pdf)

Let \(Y=X^{1/L^{1/4}}\). Count only prime factors \(q\le Y\) coprime to \(2dM\). For a squarefree product \(s\) of \(j\) such primes, \(s\mid x\) prescribes one reduced class mod \(Ms\), with expected probability \(1/\varphi(s)\) among primes in the fixed progression. For every fixed \(j\) one has \(MY^j<X^{1/3}\) eventually. Summing the errors in these expectations over such \(s\) is \(O_{j,B,M}((\log X)^{-B})\) for every fixed \(B\), by Bombieri–Vinogradov. For clarity, first normalize by \(\operatorname{li}(X)/\varphi(M)\). Replacing it by the actual number of primes in the progression has relative error \(O_{B,M}((\log X)^{-B})\). In the \(j\)-th raw moment each support of an ordered tuple occurs at most \(j^j\) times. Therefore the truncated count has, to arbitrary inverse-log accuracy in each fixed raw moment, the same moments as a sum of independent Bernoulli variables with parameters \(1/(q-1)\). The fixed-progression normalization introduces at most a further factor \(O_j((1+L)^j)\) in that error, absorbed by increasing \(B\).

The independent sum has mean and variance \(L+O(\log L)\): \(\log\log Y=L-\tfrac14\log L\), and the sum of the squared probabilities is bounded. Its centered and normalized moments converge to the Gaussian moments. For example, in each centered moment expansion singleton indices vanish; pairings give the Gaussian leading term, and terms with fewer distinct indices have lower order since each bounded centered Bernoulli moment of order at least two is at most its variance in absolute value. The same holds for the actual truncated count by the raw-moment comparison. Gaussian moments determine the distribution. There are at most \(O(L^{1/4})=o(\sqrt L)\) prime factors of \(x\) exceeding \(Y\), by multiplying them. The finitely many excluded primes change \(\omega\) by \(O_{d,M}(1)\). This proves \((\omega(x)-L)/\sqrt L\Rightarrow\mathcal N(0,1)\).

Let \(\Omega\) count prime factors with multiplicity. The expectation of \(\Omega(x)-\omega(x)\) stays bounded. Indeed, for each \(q^j\mid x,\ j\ge2\), one also has \(q^j\mid p+d\). For \(q^j\le X^{1/3}\) and \(q\nmid d\), Brun–Titchmarsh in the class \(-d\bmod q^j\), divided by the number of sampled primes, bounds the probability by \(O_M(1/\varphi(q^j))\). These bounds sum to \(O_M(1)\). A prime factor of \(d\) cannot divide \(x\) once \(p>d\). For \(X^{1/3}<q^j\le X+d\), bound the count by all integers in the progression, at most \(X/q^j+1\). The number of prime powers with exponent at least two up to \(T\), counted with their exponents, is \(O(\sqrt T\log T)\). Dyadic summation makes the combined large-power contribution \(O_d(X^{5/6}\log X+\sqrt X\log X)\) before division by the number of sampled primes. Markov's inequality now gives \(\Omega(x)-\omega(x)=O_{\mathbb P}(1)\).

Finally,
\[
  0\le\log\tau(x^2)-(\log3)\omega(x)
             \le(\log3)(\Omega(x)-\omega(x)),
\]
by \(3\le 2e+1\le3^e\) for \(e\ge1\). Since \(p\nmid x\), \(\tau(m^2)=3\tau(x^2)\). Combining these estimates with the divisor asymptotic proves the stated Gaussian limit. The normal-order formulation with \(\log\log p\) follows since primes \(p\le\sqrt X\) have negligible relative frequency.

## The assigned residual case

The specific Erdős–Straus reduction imposes congruences mod \(840,11,13\) and two divisor filters: every divisor of \(p+4\) and of \(4p+1\) avoids \(3\bmod4\). These last filters depend on all prime factors. The density theorem above concerns fixed arithmetic progressions. The unbounded assertion with these two simultaneous filters remains open in this work.

The independent finite enumeration in [check_residues.py](check_residues.py) finds every prime satisfying all the exact residual hypotheses up to \(10^8\), then finds its smallest attainable first denominator by exhausting the divisor pairs in successive displacements. It checks the strict inequalities and \(4xyz=p(xy+xz+yz)\) directly for every witness. The run found **16,578** qualifying primes. Exactly **6,672** attained the smallest possible integer \((p+3)/4\). The largest required displacement was 59, first attained at \(p=118801\) with \((x,y,z)=(29715,59834124,5077395546660)\). The previous team note by @volskew90 counted 66 primes below 200,000 and identified the nonempty residual problem. The enumerator supports replay with any specified bound; its simple trial-division prime list is sized for the finite verification described here.

## Reproducing the finite checks

The Lean certificate verifier checks a blocking divisor or an explicit strict Egyptian fraction for each relevant candidate. Its soundness proof covers every prime in the finite interval, including the sieve exclusions. The generated proof uses kernel evaluation of ordinary natural-number arithmetic. The external certificate generator supplies witnesses, and Lean checks each witness. For this bound the witness format uses a six-bit displacement and a 64-bit word per surviving residue candidate.

Use a Mathlib-cached checkout of [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1. Run these commands from this archive directory.

```sh
python3 check_residues.py 100000000
OMA_FC=/absolute/path/to/formal-conjectures bash run_bounded.sh 100000000
```

The finite theorem and divisor equivalences have Lean kernel proofs. The Gaussian and relative-density-one statements have written proofs. Research contribution by Connor Anderson (@connoranderson), using OpenAI Codex (project model tag gpt-6.2-astra).
