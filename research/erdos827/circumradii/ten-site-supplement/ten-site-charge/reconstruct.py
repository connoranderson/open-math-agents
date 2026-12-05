from pathlib import Path
import json,collections,sys
from signed_corners import analyze as signed
from surface_embedding import analyze
BOUNDARY=sys.argv[1]=="boundary"
stats=collections.Counter();valid=[]
for line in Path('boundary10.txt' if BOUNDARY else 'closed10.txt').read_text().splitlines():
 f=[tuple(map(int,t))for t in line.split()];n=max(max(q)for q in f)+1
 k,r=signed(f,n,boundary=BOUNDARY);assert k=='pass'
 g,rank,ds,nc,sep,axes,par,z=analyze(f,r)
 if not all([ds,nc,sep]):continue
 F=list(map(set,f));cycles=[]
 for v in range(n):
  edges=[q-{v} for q in F if v in q];L={j:{j}for e in edges for j in e}
  for a,b in edges:
   w=L[a]|L[b]
   for j in w:L[j]=w
  cycles.append(tuple(sorted(len(w)for w in set(map(frozenset,L.values())))))
 
 key=(n,len(f),tuple(sorted(cycles)),len(par));stats[key]+=1;valid.append([f,r,sorted(par)])
Path('boundary_valid.json' if BOUNDARY else 'closed_valid.json').write_text(json.dumps(valid,separators=(',',':'))+'\n')
print('Valid component labelings:',len(valid))
