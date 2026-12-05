# Eight squared magnitudes and sixteen hyperbola points

For each positive number τ in {2+√5, 3, 1, √5−2}, take the number τ+√(1+τ²) and its reciprocal. The resulting eight positive numbers are pairwise distinct. They obstruct the assertion that any eight positive magnitudes contain five whose ten values of F are distinct, where

    F(a,b,c) = abc + 1/(abc) + a + 1/a + b + 1/b + c + 1/c.

Write r=√2, s=√5, p=√(10+4√5). In increasing order, the eight numbers are

    p−s−2,   rs−3,   r−1,   (s−2)(p−1),
    (s−2)(p+1),   r+1,   rs+3,   p+s+2.

Reflection of this list reverses each number into its reciprocal. A calculation in the basis 1,r,s,rs,p,rp,sp,rsp verifies every inverse identity and all 56 values from three distinct indices. There are 15 distinct values of F. Of the 56 five-subsets, 24 have seven distinct values, 12 have eight, and 20 have nine. The standalone script countereight.py uses integer addition and multiplication with r²=2, s²=5 and p²=10+4s. Outward-rounded rational intervals with scale 10²⁰ separate all 15 real values by more than 0.319, establishing that unequal displayed labels are distinct as real numbers.

For each of the eight numbers x, take the two points (t,1/t) with t=±√x. These give 16 distinct points on the normalized rectangular hyperbola. The value of F on three squared parameters equals four times their squared circumradius. A five-set using five different squared parameters therefore repeats a circumradius by the preceding calculation. If two of the selected parameters have the same square, use each of them with the same other two vertices to obtain two triangles with equal circumradii. Thus none of these 16 points' five-subsets has ten distinct circumradii. Combined with the upper theorem at 17, the example gives the exact threshold on this curve without general position.

The points include concyclic quartets. For example, for two reciprocal square values x and 1/x, the four parameters ±√x and ±1/√x have product 1. The example consequently gives a different threshold from the version with a general-position hypothesis.
