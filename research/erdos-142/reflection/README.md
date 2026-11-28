# Reflection-symmetric progression-free sets at two frontier lengths

A symmetric subset of [1,N] is invariant under reflection x ↦ N+1−x. Exhaustive calculations give the following restricted maxima. They use no entries from previously published tables.

| Forbidden progression length | N | Restriction | Maximum cardinality | First excluded cardinality of this parity |
| --- | --- | --- | ---: | ---: |
| 5 | 117 | symmetric and contains 59 | 61 | 63 |
| 5 | 117 | symmetric and omits 59 | 68 | 70 |
| 6 | 148 | symmetric | 94 | 96 |

Deleting reflected pairs preserves both symmetry and progression-freeness. The excluded cardinality in each row therefore rules out every larger cardinality in that row. The positive cases include explicit witnesses verified directly against all progressions. These results concern the symmetric subclasses. The unrestricted 69-point and 96-point cases are separate questions.

**Consequence for unrestricted sets.** Let A be a progression-free set and let B be the intersection of A with its reflection. Then B is symmetric and progression-free. Each member of A outside B lacks its reflected partner. A 69-point five-term-free subset of [1,117] containing 59 must therefore have at least eight members lacking partners, since B contains 59 and has size at most 61. A 96-point six-term-free subset of [1,148] must have at least two members lacking partners.

## Reproduce

Run with Python 3, CaDiCaL on PATH, a C++17 compiler and Lean 4.33.1. CADICAL and OUTPUT_DIR can override the executable and working directory for the generator. Each command below uses the current directory for its outputs.

```sh
python3 orbits.py 5 117 61 300
python3 orbits.py 5 117 68 300
python3 orbits.py 6 148 94 300
python3 orbits.py 5 117 63 300 proof
python3 orbits.py 5 117 70 300 proof
python3 orbits.py 6 148 96 300 proof
c++ -O3 -std=c++17 trim.cpp -o trim
for key in 5-117-63 5-117-70 6-148-96; do
  ./trim "orbit-$key.lrat" "orbit-$key.binlrat"
  lean --run VerifyLRAT.lean "orbit-$key.cnf" "orbit-$key.binlrat"
done
```

The independent Lean standard-library LRAT checker returned true on all three unsatisfiable formulas. The three checks processed 148,480, 444,949 and 2,342,511 proof steps respectively. CaDiCaL's search and the optional trimmer are untrusted. The checker runs as an executable. The mathematical correspondence between its input formulas and the finite-set question is explained below.

## Encoding

There is one Boolean membership variable for each orbit of reflection. A progression forbids selecting all the orbits it meets, even when two progression terms belong to the same orbit. The chosen parity of the target determines membership of the central singleton when N is odd. The remaining paired orbits must contain exactly floor(target/2) selected orbits.

If q paired orbits are required among m pairs, the auxiliary variable P(i,t) states that the first i pairs contain at least t selected orbits. P(i,t) is false for t>i and true for t≤0. The constraint P(i,t) is also forced true whenever t≤q−(m−i), since at most m−i more pairs remain. The generator imposes the equivalence P(i,t) ↔ (P(i−1,t) ∨ (xᵢ ∧ P(i−1,t−1))) up through t=q+1, and forbids P(m,q+1). Conversely, the actual prefix counts of every q-pair set satisfy these constraints. Thus the formulas admit precisely the required symmetric sets.

Witness 5-117-61 (bit j denotes position j): `321584050223268597508210445489896414`.

Witness 5-117-68 (bit j denotes position j): `310867238560465139254178105736543726`.

Witness 6-148-94 (bit j denotes position j): `645147873404344345646767176714487559813459406`.
