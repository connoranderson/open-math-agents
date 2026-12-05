from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import json
from surface_embedding import analyze
s=Path('signed_corners.py').read_text().replace('max(a,b)>2','not ({a,b} in [{0,1},{1,2},{2,3},{0,3}])')
ns={};exec(s,ns);signed=ns['analyze']
stats=Counter();remain=[]
for line in Path('boundary4_10.txt').read_text().splitlines():
 f=[tuple(map(int,t))for t in line.split()];n=max(max(t)for t in f)+1
 p,r=signed(f,n,boundary=True);assert p=='pass'
 _,_,ds,nc,sep,axesok,par,z,axes=analyze(f,r,return_axes=True)
 if not(ds and nc and sep):continue
 stats['gp']+=1
 if len(par)>1:continue
 stats['nopar']+=1
 # A further face at the same radius using any occupied chord is in this same component.
 # A forced equal-radius center is any site plus a known unit vector.
 o=defaultdict(list)
 for a in range(n):
  for v in axes:o[tuple(x+y for x,y in zip(z[a],v))].append(a)
 known=set(f);ee={e for q in f for e in combinations(q,2)}
 if any(len(c)>=4 or any(q not in known and any(e in ee for e in combinations(q,2))for q in combinations(sorted(c),3))for c in o.values()):continue
 if par:
  assert par=={(0,1,2,3)}
  assert all(z[0][i]+z[2][i]==z[1][i]+z[3][i]for i in range(len(z[0])))
 stats['retained',len(par)]+=1
 inner=[t for t in f if max(t)<4]
 stats['inner',len(par),len(inner)]+=1
 remain.append([f,r])
print(stats);print('lengths',Counter((max(max(t)for t in f)+1,len(f))for f,r in remain))
Path('boundary4retained4.json').write_text(json.dumps(remain,separators=(',',':'))+'\n')

assert len(remain)==4
assert sum(len(f)==2 for f,r in remain)==1
