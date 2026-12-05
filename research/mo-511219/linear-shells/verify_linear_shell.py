"""Exact rational constants for the uniform linear shell argument."""
from fractions import Fraction as F
from math import comb

r=F(1,128)
delta=F(1,32)
L=1/(1-delta)
growth=64*L**3*r
deletion=r*L**4*(1+2*growth/(1-growth))
assert growth<1 and deletion<delta
log_bound=delta/(1-delta)
assert log_bound==F(1,31)
# For j=2 the inequality 128(j+1) ≤ 31·4^j holds; increasing j increases its left side by a factor at most 4/3.
assert 128*3<=31*4**2
for j in range(2,200):
    assert (j+1)*r**(-(j+1))*log_bound<=512**j
assert F(1,8)*F(8,7)+1==F(8,7)
assert 2*F(8,7)+F(3,8)<3
assert (1-F(3,8))>0 and (1+F(3,8))/(1-F(1,7))<2
for t in range(1,101):
    catalan=comb(2*t+2,t+1)//(t+2)
    assert catalan<=2*4**(t-1)
r=F(1,56)
p=F(1,10)
q=1-p
assert 4*r*L**3<=p*q*q
assert r*L**4/q**4 < delta
assert max(F(56,31)*(j+1)*F(7,8)**j for j in range(7))<=6
assert F(7,8)*F(8,7)==1
assert F(1,8)+F(1,8)*F(48,7)<1
assert 2*F(48,7)+F(18,8)<18
assert 2+F(18,8)<5
assert 1-F(5,8)>0 and (1+F(5,8))/(1-F(1,8))<2
print(f'Radius {r}, one-site logarithmic bound {log_bound}, scale 64.')
print('Strict log-concavity follows throughout 1024k ≤ n−3.')
