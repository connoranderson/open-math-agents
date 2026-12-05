# Nine squared parameters force five distinct-radius points

Write a point on the standard rectangular hyperbola as (t, 1/t). Let x, y and z be the squares of three distinct nonzero parameters. Four times the squared circumradius is

    F(x,y,z) = h(xyz) + h(x) + h(y) + h(z),    h(x) = x + 1/x.

For any nine distinct positive values x₀ < ⋯ < x₈, five of them have pairwise distinct values of F on their ten triples. There is no restriction on whether a product of four values equals one. Among 17 distinct signed parameters at least nine squares are distinct, since every square has at most two real square roots. Choosing representatives of the good five proves the geometric result. [Nine sorted magnitudes](NineResult.lean) · [Geometric theorem](NineConsequences.lean)

## The finite comparisons

For a four-set Q let p(Q) be the product of its entries. Record its comparison with one. Increasing one entry strictly increases the product. For two triples with a common edge, the identity

    F(t,a,z) − F(t,a,w) = (z−w)(ta+1)(tazw−1)/(tazw)

determines their ordering, including equality. If a five-set has no quartet with product one, an equality of two triangle values must therefore be one of the 15 pairs of triples that meet in just one vertex. If their common vertex is j and their other entries are a,b and c,d, use the identity

    (F(s,a,b)−F(s,c,d)) − (F(j,a,b)−F(j,c,d))
        = (s−j)(ab−cd)(1+1/(sjabcd)).

An equality at j determines the strict order at every other eligible anchor s. Indeed ab and cd are different. If they were equal, equality at j would give h(a)+h(b)=h(c)+h(d). Since h(a)+h(b)=(a+b)(1+1/(ab)), both the sum and product of the two pairs would agree, forcing the pairs to be identical. The same pairing therefore cannot have two different anchors of equality. [Comparison identities](SignedOrder.lean) · [Fifteen choices](SignedFive.lean)

Consider any seven of the nine magnitudes. If its four smallest have product greater than one, the seven-magnitude theorem already gives a good five. If its four largest have product less than one, take reciprocals and reverse the order. The same theorem applies because reciprocation preserves F. [Seven-magnitude theorem](HighSeven.lean) · [Boundary comparison](NineBase.lean)

The finite argument supposes every five-set is bad. It uses transitivity and totality of the triangle order, the three possible quartet signs, and the preceding comparisons. A five-set permits an equality either because it contains a unit-product quartet or because it contains one of the fifteen single-vertex pairs. These constraints are inconsistent on nine magnitudes.

The proof uses 4,464 input clauses and 2,197 derived clauses. The retained derivations have 13,224 unit-propagation or contradiction steps. To verify a derived clause, assume the negation of every one of its literals. Each cited earlier clause then forces one more literal or yields a contradiction. The last derived clause has no literals. The archive encodes each step as an ordinary Lean proof term and each geometric premise as a lemma about real numbers. The kernel checks the proofs without running an external satisfiability solver. [First geometry module](NineG0.lean) · [First propositional module](NineR0.lean) · [Last propositional module](NineR10.lean) · [Replay](README.md#replay)

## How the count reaches 368 and 1,868

Every nine-point selection with distinct squared parameters contains a good five. Among ten such points, count the good fives in their nine-point subsets. Each fixed good five occurs five times, which gives at least two different good fives. Repeating the deletion count with integer rounding gives at least 4, 7 and 12 good fives among 11, 12 and 13 distinct magnitudes respectively.

On 25 signed points, choose a parameter whose square occurs only once. Pair the other 24 points, keeping equal squares together and pairing leftover singletons. Choosing one point from each of the 12 pairs gives 12 distinct squares. Adding the distinguished point gives 13. If x good fives omit the distinguished point and y contain it, the 4,096 transversals give x ≥ 32·7 = 224 and x + 2y ≥ 32·12 = 384. Hence x+y ≥ 304. Similarities carry this count to every nondegenerate rectangular hyperbola. [Transversal count](Erdos827Bound/TransversalGrowth.lean) · [Geometric transfer](Erdos827Bound/ConicGrowth.lean)

For counting in an arbitrary configuration, the proof separates quadrilaterals with many cycle apices from those with few. Many apices furnish points on one rectangular hyperbola. Deleting one point at a time extends the 25-point conic count to larger conic subsets. With few apices, the wedge and shadow counts from the [59-point argument](FiftyNineProof.md) bound the total number of poor five-sets. At 59 points, a parity calculation forces at least three apices to fall short of the local maximum and saves at least 84 pairs. At 60 points, the strengthened shadow count applies even when a quadrilateral has as many as 30 cycle apices. The resulting unconditional guarantees are at least 368 good fives at 59 and at least 1,868 at 60. [Local count](Erdos827Bound/StableBudget.lean) · [59 points](Erdos827Bound/NineYield.lean) · [60 points](Erdos827Bound/LargeConicYield.lean)
