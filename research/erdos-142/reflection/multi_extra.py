"""Encode arbitrary placements of a symmetric even core plus distinct extras."""
import os,sys
from pathlib import Path

k,n,core,target,D=map(int,sys.argv[1:6])
assert 2<=k and 0<core<=target and core%2==0 and core<=n and n-1<=D
root=Path(os.environ.get("OUTPUT_DIR","."))
header,old=(root/f'orbit-{k}-{n}-{core}.cnf').read_text().split('\n',1)
_,_,v,cs=header.split()
new_id=int(v)
def fresh():
    global new_id
    new_id+=1
    return new_id
rows=set()
def clause(*z):
    if any(x is True for x in z):return
    key=frozenset(x for x in z if x is not False)
    if any(-x in key for x in key):return
    rows.add(tuple(sorted(key)))
def neg(x):
    return not x if type(x) is bool else -x
def need(xs,r):
    # A true prefix threshold requires an actual previous witness or an additional point.
    prev=[True]+[False]*r
    for i,x in enumerate(xs):
        cur=[True]+[fresh() if j<=i+1 else False for j in range(1,r+1)]
        for j in range(1,min(r,i+1)+1):
            clause(neg(cur[j]),prev[j-1])
            clause(neg(cur[j]),x,prev[j])
        prev=cur
    clause(prev[r])
# The smallest core point is at most limit, since it has core/2 distinct representatives on the left.
limit=n//2-core//2+1
first=int(os.environ.get('FIRST_ORBIT','0'))
if first:
    assert 1<=first<=limit
    for i in range(1,first):clause(-i)
    clause(first)
    limit=first
domain=range(n+1-limit-D,limit+D+1)
extra={z:fresh() for z in domain}
full={}
for z in domain:
    if 1<=z<=n:
        x=min(z,n+1-z)
        y=fresh()
        clause(-y,extra[z],x)
        clause(-extra[z],y)
        clause(-x,y)
        clause(-extra[z],-x)
        full[z]=y
    else:full[z]=extra[z]
for x in domain:
    for y in range(x+D+1,domain.stop):
        clause(-full[x],-full[y])
for d in range(1,D//(k-1)+1):
    for a in range(domain.start,domain.stop-(k-1)*d):
        clause(*(-full[a+i*d] for i in range(k)))
need(list(extra.values()),target-core)
# Reflection allows a majority of the extra points to lie on the left including the center.
need([extra[z] for z in domain if 2*z<=n+1],(target-core+1)//2)
if "maximal" in sys.argv[6:]:
    assert k==5
    def radial(r):
        raw=n+1+r
        if raw%2:return False
        z=raw//2
        return min(z,n+1-z) if 1<=z<=n else False
    for z in range(1,n+1):
        r=abs(2*z-(n+1))
        if not r:continue
        a,b=radial(3*r),radial(5*r)
        c,d=(radial(r//3),radial(5*(r//3))) if r%3==0 else (False,False)
        for left in (a,b):
            for right in (c,d):clause(-extra[z],left,right)
    # A core maximal under reflected-pair addition cannot have both members
    # of another interior orbit in any free extension. A 32-pair core plus
    # the fixed midpoint would exceed the previously certified 61 bound.
    if core>=62 and n%2 and n<=117:clause(-extra[(n+1)//2])
    for z in domain:
        other=n+1-z
        if z<other and 1<=z and other<=n:clause(-extra[z],-extra[other])
    if first and D<=n and core>=62 and n<=117:
        # Each interior singleton lacking its opposite needs a distinct selected
        # radius b=5u with exactly one of u and 3u occupied. All exterior
        # singletons are on one side, and there are at most 1-min(domain) of them.
        required=target-core-max(0,1-domain.start)
        flags=[]
        for u in range(1,(n+1-2*first)//5+1):
            b=radial(5*u)
            if b is False:continue
            flag=fresh()
            flags.append(flag)
            c,e=radial(u),radial(3*u)
            clause(-flag,b)
            clause(-flag,c,e)
            clause(-flag,neg(c),neg(e))
        if required>0:need(flags,required)
    suffix="-maximal"
else:suffix=""
if first:suffix+=f"-first{first}"
path=root/f'extras-{k}-{n}-{core}-{target}-{D}{suffix}.cnf'
with path.open('w') as f:
    print('p cnf',new_id,int(cs)+len(rows),file=f)
    f.write(old)
    for cl in sorted(rows):print(*cl,0,file=f)
print(path.name,new_id,int(cs)+len(rows))
