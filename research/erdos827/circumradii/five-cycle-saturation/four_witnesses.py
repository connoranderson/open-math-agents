"""Rational fixed-point verification of four simultaneous C5 opposite-site witnesses."""
from fractions import Fraction as F
from itertools import combinations
S=2**100
R=2**-25
class I:
 def __init__(self,l,r=None):self.l=l;self.r=l if r is None else r
 @classmethod
 def val(cls,x):
  if isinstance(x,cls):return x
  y=F(x)*S
  return cls(y.numerator//y.denominator,-((-y.numerator)//y.denominator))
 def __add__(a,b):
  b=I.val(b);return I(a.l+b.l,a.r+b.r)
 __radd__=__add__
 def __neg__(a):return I(-a.r,-a.l)
 def __sub__(a,b):return a+-I.val(b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  b=I.val(b);q=[x*y for x in (a.l,a.r) for y in (b.l,b.r)]
  return I(min(q)//S,-((-max(q))//S))
 __rmul__=__mul__
 def inv(a):
  assert a.l*a.r>0
  return I((S*S)//a.r,-((-(S*S))//a.l))
 def __truediv__(a,b):return a*I.val(b).inv()
 def mag(a):return max(abs(a.l),abs(a.r))
 def nz(a):return a.l>0 or a.r<0
class D:
 def __init__(self,v,g=None):self.v=I.val(v);self.g=g or [I.val(0)]*4
 @classmethod
 def val(cls,x):return x if isinstance(x,cls)else cls(x)
 def __add__(a,b):
  b=D.val(b);return D(a.v+b.v,[x+y for x,y in zip(a.g,b.g)])
 __radd__=__add__
 def __neg__(a):return D(-a.v,[-x for x in a.g])
 def __sub__(a,b):return a+-D.val(b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  b=D.val(b);return D(a.v*b.v,[x*b.v+y*a.v for x,y in zip(a.g,b.g)])
 __rmul__=__mul__
 def __truediv__(a,b):
  b=D.val(b);iv=b.v.inv();v=a.v*iv
  return D(v,[(x-v*y)*iv for x,y in zip(a.g,b.g)])
def add(u,v):return (u[0]+v[0],u[1]+v[1])
def sub(u,v):return (u[0]-v[0],u[1]-v[1])
def mul(u,v):return (u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0])
def cj(u):return u[0],-u[1]
def n2(u):return u[0]*u[0]+u[1]*u[1]
def ev(xs):
 v=[(D(1),D(0))]
 for x in xs:v.append(((1-x*x)/(1+x*x),2*x/(1+x*x)))
 b=[add(v[i-1],v[i])for i in range(5)]+[(D(0),D(0))]
 def tr(a,c):return sub(b[a],b[c])
 def eq(a,b,c,d):return mul(mul(tr(a,c),tr(a,d)),cj(mul(tr(b,c),tr(b,d))))[1]
 def ortho(a,b,c,d):return mul(mul(tr(a,c),tr(b,d)),cj(mul(tr(b,c),tr(a,d))))[1]
 def area(a,b,c):return mul(tr(a,c),cj(tr(b,c)))[1]
 f=[eq(i,(i+3)%5,5,(i+1)%5) for i in range(3)]+[eq(5,1,3,4)]
 return f,b,eq,ortho,area
x0=[I(I.val(F(s)).l)for s in ['7.672193726825975','3.228314566152014','0.615085447206943','0.369279122278752']]
rad=S//2**25
def dual(box):
 return [D(x,[I.val(int(i==j))for j in range(4)])for i,x in enumerate(box)]
mid,_,_,_,_=ev(dual(x0))
box=[I(t.l-rad,t.r+rad)for t in x0]
f,b,eq,ortho,area=ev(dual(box))
# Invert a rational midpoint Jacobian, then use a dyadic outward enclosure of it.
jac=[[F(u.l+u.r,2*S)for u in row.g]+[F(i==j)for j in range(4)]for i,row in enumerate(mid)]
for i in range(4):
 j=next(j for j in range(i,4)if jac[j][i])
 jac[i],jac[j]=jac[j],jac[i]
 h=jac[i][i];jac[i]=[x/h for x in jac[i]]
 for j in range(4):
  if j!=i:
   c=jac[j][i];jac[j]=[x-c*y for x,y in zip(jac[j],jac[i])]
M=[list(map(I.val,row[4:]))for row in jac]
rho=max(sum((I.val(i==j)-sum(M[i][k]*f[k].g[j]for k in range(4))).mag()for j in range(4))for i in range(4))
err=max(sum(M[i][k]*mid[k].v for k in range(4)).mag()for i in range(4))
assert rho<S and err*S+rad*rho<rad*S,(rho/S,err/S,rad/S)
for a,c,d in combinations(range(6),3):assert area(a,c,d).v.nz(),(a,c,d)
for a,c,d,e in combinations(range(6),4):assert ortho(a,c,d,e).v.nz(),(a,c,d,e)
# The nonadjacent pairs at the apex have squared circumradius different from one.
for a in range(5):
 c=(a+2)%5
 sign=n2(b[a])*n2(b[c])*n2(sub(b[a],b[c]))-4*area(5,a,c)*area(5,a,c)
 assert sign.v.nz()
# The fifth opposite-site quartet really has four different radii.
a,c,d,e=5,4,0,2
for p in combinations([a,c,d,e],2):
 q=[v for v in [a,c,d,e]if v not in p]
 assert eq(*p,*q).v.nz()
print('Four locally saturated edges, with all five apex link edges exactly of radius one.')
print('Tangent half-angle box radius 2^-25. Infinity-norm contraction bound',float(F(rho,S)), 'and residual bound',float(F(err,S)))
