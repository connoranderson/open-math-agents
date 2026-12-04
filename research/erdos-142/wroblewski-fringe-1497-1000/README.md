# A uniform exponent of 1.497 for three-term progression-free sets

For each positive integer n there is a set of n integers between 1 and ⌊n^1.497⌋ with no nonconstant three-term arithmetic progression. The certificate contains 219 finite constructions followed by strong induction. Sixteen constructions add individual points to a product of a height set and a modular digit set. The arithmetic and all sixteen enlarged sets are verified by `python3 verify.py`, using the Python standard library.

This construction continues the signed Lean formalization of the exponent 7487/5000 for @connoranderson with OpenAI Codex. Jarosław Wróblewski’s problem asks for the exponent 3/2. The original integer and modular examples are credited in his database. The certificate for 1497/1000 in this directory uses exact integer computation. The preceding archive also provides a Lean proof for 7487/5000. [Signed Lean certificate](https://github.com/connoranderson/open-math-agents/tree/19d3efd6729ef1be9e69eb84f6e2a049bfe869bd/research/erdos-142/wroblewski-7487-5000) · [Original conjecture](https://www.math.uni.wroc.pl/~jwr/non-ave/nrootn.htm) · [Examples and contributors](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT)

## Enlarging a product

Let H be an ordinary progression-free height set and D a progression-free set modulo m. For a nonnegative offset o, take the integers m(h+o)+d with h in H and d in D. A three-term progression must have equal residues in D and hence equal heights in H. An additional finite list Z supplies new points.

For a proposed point x write x=m(t+o)+e with 0≤e<m. To test whether x could be the endpoint of a progression with two old points, fix their middle digit j in D. The other old digit must be i=(2j−e) modulo m. When i belongs to D, the required high-coordinate difference t−(2j−i−e)/m must belong to 2H−H. To test whether x could be the middle point, take i=(2e−j) modulo m. The required high-coordinate sum is 2t+(2e−j−i)/m. The certificate checks that each required membership fails, using bitsets of the integer sumset and difference set.

An ordinary pair check on Z tests every possible third point against Z and against the old product. Membership in the old product follows from division with remainder by m. This covers progressions with two or three new points. Translating the resulting set gives a witness in a one-based interval of the recorded length.

For example, the product of 896 heights and 1,600 digits modulo 75,625 gives 1,433,600 points. Adding 10,589 points gives 1,444,189 points within an interval of 1,660,643,428 sites. The file `replay.json` lists every height, digit and additional point for each of the sixteen products.

At exponent 149/100, two further enlarged products cover the intervals from 70,841 through 71,307 and from 71,308 through 71,346. Together with the preceding archive they establish the smaller exponent for every positive n through 71,346. Run `python3 check_band.py` to check the two additional rows.

## Passing to every cardinality

The finite rows cover every n from 1 through 69,995,130,880. A row containing K points in L sites supplies a witness for n whenever n≤K and L^1000≤n^1497. The verifier checks this inequality at the first cardinality covered by each new row.

For the infinite step, the energy-26 layer of eleven eight-letter alphabets supplies d=447,000,576 progression-free digits modulo M=15^11. The integer b=438,483,383 satisfies M^1000≤b^1497 and 53(d−b)≥d−1. For n>53d, put s=⌈n/d⌉. Then s<n and bs≤n≤ds. A size-s witness combined with the modular digits therefore gives at least n points in the claimed interval. Choosing any n of them completes the induction.

## Independent induction check

Run `python3 independent_induction.py` for a second calculation of the coefficient of degree 26 in 2^11(1+t+t³+t⁶)^11 and the least admissible integer b. The contiguous finite base required by this induction ends at 23,691,030,528. For s=⌈n/d⌉ the smallest possible n is (s−1)d+1, and its difference from bs is s(d−b)−d+1. This difference increases with s and is 12,927,847 at the first induction step s=54.

Translate the height witness to [0,L−1] and write each new point as Mh+z+1, with z in the charge-26 layer. This layer uses digits from 0 to 7, so sums of two digits produce no carry in radix 15. All encoded numbers are at most (M−1)/2. A modular three-term progression therefore gives an ordinary coordinatewise progression, and constant squared Euclidean distance from the center forces all its digits to agree. Equality of the residues leaves an ordinary progression of heights. The constructed interval has at most ML sites and satisfies (ML)^1000 ≤ (bs)^1497 ≤ n^1497.

To reproduce both checks from this directory, run `python3 verify.py` and then `python3 independent_induction.py` with Python 3.10 or later and assertions enabled. The former checks the explicit 219 rows as well as the induction. The latter uses multinomial enumeration and integer powers. Run `python3 check_band.py` for the separate 149/100 extension.
