from pathlib import Path
from itertools import permutations,product
from collections import defaultdict,Counter
import json
T=json.loads(Path('closed_types.json').read_text())
def same(f,g):
 n=max(max(q)for q in f)+1
 a=Counter(v for q in f for v in q);b=Counter(v for q in g for v in q)
 src=defaultdict(list);dst=defaultdict(list)
 for v in range(n):src[a[v]].append(v);dst[b[v]].append(v)
 if {k:len(v)for k,v in src.items()}!={k:len(v)for k,v in dst.items()}:return False
 F={tuple(sorted(t))for t in g}
 for p in product(*(permutations(dst[k]) for k in src)):
  lab={u:w for vs,ws in zip(src.values(),p)for u,w in zip(vs,ws)}
  if all(tuple(sorted(lab[v]for v in q))in F for q in f):return True
 return False
data=json.loads(Path('closed_valid.json').read_text())
for f,r,p in data:
 n=max(max(q)for q in f)+1
 assert any(N==n and len(p)==len(P) and same(f,g)for N,g,P,_ in T)
print('Verified all',len(data),'closed candidates are isomorphic to an enumerated template.')
