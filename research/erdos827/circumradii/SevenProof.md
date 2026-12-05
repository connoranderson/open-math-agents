# Thirteen points on a rectangular hyperbola in general position

Take a nonzero real parameter $t$ and the point $(t,1/t)$. The smallest number of such points guaranteeing five with pairwise distinct triangle circumradii is **13** under the general-position hypotheses. A twelve-point example attains the lower bound. The corresponding threshold for strictly increasing positive squared parameters with no four distinct entries of product one is **7**. [Least-threshold statements](SharpGeneralPosition.lean) · [Twelve-point example](TwelveProof.md)

## Passing to one branch

Among 13 signed parameters, seven have the same sign. Squaring preserves distinctness on either branch. Any four of the selected parameters have positive product. If their squared product were one, their signed product would be one as well, putting the four on a circle. General position excludes this. The seven squared parameters therefore satisfy the hypotheses of the magnitude theorem. Selecting five with ten distinct triangle values gives the desired five original points. [Geometric transfer](SignedTransfer.lean) · [Magnitude theorem](SevenMixResult.lean)

## The seven-parameter calculation

Write $x_i=t_i^2$ and $u_i=\log x_i$. The triangle value $F(x_i,x_j,x_k)$ equals four times the squared circumradius. Define
$$
w_{ij}=2\log(1+x_ix_j)-u_i-u_j.
$$
The sum $w_{ij}+w_{ik}+w_{jk}$ equals $2\log F(x_i,x_j,x_k)$. These weights satisfy strict inequalities from the order of the $x_i$, strict convexity of $2\log(2\cosh(s/2))$, and its derivative bound in absolute value. If a five-set repeats a radius, two triangles must have exactly one index in common. Two triangles with a common edge and equal values would yield a forbidden unit quartet. The calculation considers all 21 five-sets and all 15 possible single-index witnesses for each. [Logarithmic identities](SevenLogWeights.lean) · [Collision witnesses](SignedFive.lean)

Two further comparisons supply the nonlinear part. For an edge weight, the sum and difference of two log-parameter sums determine a product of hyperbolic cosines. Comparing the absolute arguments term by term gives an inequality between two sums of edge weights. For a collision with common index $j$, equality of triangle values also implies equality of the sums of three hyperbolic cosines with arguments $u_j+u_a+u_b$, $u_a$, and $u_b$ on one side, and the corresponding three arguments on the other. Strict dominance after a permutation rules out that collision. [Two-edge comparisons](SevenEdgeCompare.lean) · [Shared-index identity](SevenCollisionCosh.lean)

## The finite certificate

The retained contradiction uses 9,252 initial clauses. Of these, 8,053 express elementary comparisons, equality witnesses or failure of all 21 five-sets. There are two boundary clauses, 525 implications about the log weights, 631 integer linear combinations, and 41 nonlinear comparisons. Each linear contradiction adds positive integer multiples of weak or strict inequalities until the coefficients vanish, with a strict summand. The nonlinear comparisons consist of 39 two-edge comparisons and two shared-index comparisons. [Order clauses](SevenOrd.lean) · [Weighted inequalities](SevenLinear.lean) · [Nonlinear clauses](SevenNonlinear.lean)

A reverse unit-propagation trace derives 3,520 further clauses in 406,945 steps. The Lean elaborator translates each trace into applications of previously proved clauses and classical propositional reasoning. Lean's kernel checks the resulting terms. The search that found the trace used numerical optimization, while replay uses only the source files in this archive. [Proof-term decoder](SevenRupElab.lean) · [Final contradiction](SevenMixResult.lean) · [Axiom audit](Audit.lean)
