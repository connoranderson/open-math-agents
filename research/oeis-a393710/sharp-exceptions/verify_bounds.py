"""Check the inequalities at the endpoints of the primorial induction exactly."""
from fractions import Fraction
from math import factorial, prod

p14 = prod([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43])
assert p14 == 13082761331670030
# The exponential series at 39 has positive terms, so this is a lower bound.
assert sum(Fraction(39**j, factorial(j)) for j in range(100)) > 5*p14
assert Fraction(7, 2)**32 > 4*p14
assert 114000000**2 < p14
lower_factor = Fraction(655, 32000) / (Fraction(7, 2)*39)
assert lower_factor * 100000000 > 2**13 + 4
assert lower_factor * 114000000 > 2**14 + 4
assert 47**15 > 4**32
print('Verified class-number threshold comparisons exactly.')
