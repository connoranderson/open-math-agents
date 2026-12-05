from itertools import combinations
from pathlib import Path
ts=list(combinations(range(9),3));n=len(ts);U=(1<<n)-1
lo=[sum(1<<j for j,z in enumerate(ts) if all(a<=b for a,b in zip(z,x))) for x in ts]
hi=[sum(1<<j for j,z in enumerate(ts) if all(a>=b for a,b in zip(z,x))) for x in ts]
w=[630-58*(sum(x)-3) for x in ts];q=[x[0] for x in ts];used=set()
def elems(m):return [i for i in range(n) if m>>i&1]
def tree(a,r):
 free=U^a^r;fi=elems(free);ai=elems(a)
 if sum(q[i] for i in ai+fi)<18 or sum(w[i] for i in ai)+sum(min(w[i],0) for i in fi)>=9072:return '.leaf'
 i=max(fi,key=lambda i:(lo[i]&free).bit_count()*(hi[i]&free).bit_count());used.add(i)
 return '(.node '+str(i)+' '+tree(a|lo[i],r)+' '+tree(a,r|hi[i])+')'
tr=tree(0,0)
s='''import JohnsonTable
open Finset JohnsonTable
namespace JohnsonCompact
inductive Branch where
  | leaf
  | node (i : Fin 84) (yes no : Branch)
deriving Inhabited

def tree : Branch :=
  '''+tr+'''
'''
for name,data in [('downList',lo),('upList',hi)]:
 s+='def '+name+' (i : Fin 84) : Finset (Fin 84) :=\n  match i.val with\n'
 for i in sorted(used):
  s+='  | '+str(i)+' => {'+','.join(map(str,elems(data[i])))+'}\n'
 s+='  | _ => ∅\n'
s+='end JohnsonCompact\n'
Path(__file__).with_name('JohnsonTree.lean').write_text(s)
