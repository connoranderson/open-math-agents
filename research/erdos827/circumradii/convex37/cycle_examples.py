from itertools import combinations, permutations
from math import isqrt
import random

def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(p):
    points=sorted(p)
    def half(seq):
        s=[]
        for v in seq:
            while len(s)>1 and det(s[-2],s[-1],v)<=0:
                s.pop()
            s.append(v)
        return s
    return half(points)[:-1]+half(points[::-1])[:-1]

def power4(a,b,c,d):
    x,y,u,v,s,t= (a[0]-d[0],a[1]-d[1],b[0]-d[0],b[1]-d[1],c[0]-d[0],c[1]-d[1])
    return (x*x+y*y)*(u*t-v*s)-(u*u+v*v)*(x*t-y*s)+(s*s+t*t)*(x*v-y*u)

def sq(a,b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2

def check(k,r,z):
    assert len(z)==k
    assert all(sq((0,0),v)==r*r for v in z)
    b=[(v[0]+w[0],v[1]+w[1]) for v,w in zip(z,z[1:]+z[:1])]
    p=[(0,0),*b]
    if len(set(p))<len(p) or len(hull(p))!=len(p):
        return False
    if any(det(*q)==0 for q in combinations(p,3)) or any(power4(*q)==0 for q in combinations(p,4)):
        return False
    equal=set()
    for i,j in combinations(range(k),2):
        A,B,C=(0,0),b[i],b[j]
        if sq(A,B)*sq(B,C)*sq(C,A)==4*det(A,B,C)**2*r*r:
            equal.add((i,j))
    assert equal=={(i,i+1) for i in range(k-1)}|{(0,k-1)}
    return True

def search(k):
    rnd=random.Random(7543+k)
    for r in (5,13,17,25,65,85):
        pool=sorted({(x,y) for x in range(-r,r+1) for y in range(-r,r+1) if x*x+y*y==r*r})
        for _ in range(50000):
            z=rnd.sample(pool,k)
            if check(k,r,z):
                return r,z
    raise ValueError(k)

if __name__=="__main__":
    for k in (5,6):
        print(k,search(k))
