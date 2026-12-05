# At least 5,746 five-point subsets among 58 points

Let \(X\) be a set of \(v\) points in the plane, with no three collinear and no four concyclic. A five-point subset is **rainbow** when its ten triangles have pairwise distinct circumradii. Write \(R\) for the number of rainbow subsets and \(t=\binom v3\).

The new estimate gives at least **5,746** rainbow five-sets at \(v=58\), **121,765** at \(v=59\), and **180,894** at \(v=60\). In particular \(n_5\le58\). The previously checked twelve-point construction supplies the other side \(13\le n_5\). [Lean endpoints](FiftyEightFull.lean) · [Twelve-point construction](../TwelveProof.md)

## Counting the pairs outside the quartet shadow

Color each triangle by its circumradius. For a fixed chord and a fixed radius, at most two triangles on that chord have the given radius. Indeed, the radius and chord fix the circumcenter up to reflection across the chord. A circle through the chord can contain at most one further site.

A **poor** quartet contains two triangles of equal color. Write \(D\) for the number of poor quartets, \(G\) for the number of five-sets containing at least one such quartet, and \(d(T)\) for the number of poor quartets containing a particular triangle \(T\). The pair cap gives \(D\le\binom v2\lfloor(v-2)/2\rfloor\).

Any nonrainbow five-set outside the shadow counted by \(G\) has a pair of same-color triangles \(T,U\) sharing exactly one vertex. Write \(J\) for the number of such unordered pairs whose five-site union is outside the shadow. Thus \(\binom v5\le R+G+J\).

Fix \(T\) and an apex \(a\in T\). The other two vertices of a partner \(U\) must lie outside \(T\), and neither can be any of the \(d(T)\) vertices extending \(T\) to a poor quartet. On the remaining \(v-3-d(T)\) sites draw an edge \(xy\) when \(axy\) has the color of \(T\). Each site has degree at most two by the chord cap on \(ax\). The number of edges is at most the number of sites. Summing over all \(T\) and their three apices counts each pair in \(J\) twice. Since \(\sum_T d(T)=4D\),
\[
 2J+12D\le3(v-3)t.
\]
This charge uses Mason Chambers's bounded-degree link estimate. It applies to any triangle coloring with the two-completion cap. [New charging lemma](UncoveredCharge.lean) · [Earlier link estimate](../Erdos827Bound/FanBudget.lean)

## The numerical bound

The previously checked refinement of MacChan1203's shadow bound gives
\[
 145G+108D\le145(v-12)D+1005t .
\]
It counts partially occupied five-sets through the boundary of families of triples in the nine-point Johnson graph. The chord cap guarantees at least 18 nonpoor quartets on nine sites. [Shadow inequality](../Erdos827Bound/ShadowOrder.lean) · [Nine-site expansion and credits](../FiftyNineProof.md)

Combining the two bounds, for every \(v\ge19\),
\[
 290\binom v5\ \le\ 290R+
 \bigl(290(v-18)-216\bigr)\binom v2\left\lfloor\frac{v-2}{2}\right\rfloor+
 \bigl(435(v-3)+2010\bigr)\binom v3 .
\]
At \(v=58\) this yields \(R\ge28728/5\), hence \(R\ge5746\). At \(v=59\) and \(v=60\) the corresponding lower bounds are \(608821/5\) and \(180894\). The Lean proof applies the inequality directly with integer arithmetic. [General counting theorem](ChargeCount.lean)

The original Erdős question asks for the least size guaranteeing a rainbow five-set. Martínez and Roldán-Pensado stated a bound of 37. The earlier signed archive identifies a missing shared-edge case in the published argument. The present proof establishes the independent bound of 58 in general position. [Erdős 827](https://www.erdosproblems.com/827) · [Martínez and Roldán-Pensado](https://arxiv.org/abs/1402.6276) · [Checked shared-edge example](../convex49/README.md)
