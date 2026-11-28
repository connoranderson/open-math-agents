from pathlib import Path
import sys
n,t=map(int,sys.argv[1:3]);b=n-t
choose=sys.argv[3] if len(sys.argv)>3 else 'all'
limit=int(sys.argv[4]) if len(sys.argv)>4 else 100
edges=[(a,d) for d in range(1,(n-1)//6+1) for a in range(n-6*d)]
entries=[(d-1)*n+a for a,d in edges]
maxe=1+max(entries)
geo=lambda e:sum(1<<(e%n+j*(e//n+1)) for j in range(7)) if e%n+6*(e//n+1)<n else 127
table=sum(geo(e)<<(e*n) for e in range(maxe))
g=f'''import Bridge

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
namespace Erdos142Cover
def fast{n} (e : ℕ) : ℕ := if e<{maxe} then (({hex(table)} : ℕ) >>> (e*{n})) % (2^{n}) else 127

theorem fast{n}_eq : fast{n}=geo {n} := by
  have small : ∀ e : Fin {maxe}, fast{n} e = geo {n} e := by decide
  funext e
  by_cases h : e<{maxe}
  · exact small ⟨e,h⟩
  · have hbad : ¬ e%{n}+6*(e/{n}+1)<{n} := by omega
    simp only [fast{n},if_neg h,geo,if_neg hbad]
    decide

end Erdos142Cover
'''
Path(f'Fast{n}.lean').write_text(g)
src=iter(map(int,Path(f'cover-{n}-{t}.txt').read_text().split()))
def load(b):
 q=next(src)
 if q==-1:return(1,q,entries[next(src)],None)
 if q==-2:return (1,q,[entries[next(src)] for _ in range(b+1)],None)
 a=load(b);z=load(b-1) if b else (1,-1,0,None)
 return (a[0]+z[0]+1,q,a,z)
tree=load(b)
def expr(node):
 sz,q,a,b=node
 if q==-1:return f'.empty {a}'
 if q==-2:return '.many ['+','.join(map(str,a))+']'
 return f'.split {q} ({expr(a)}) ({expr(b)})'
defs=[];shards=0;nodes=0
def gen(node,A,D,b):
 global shards,nodes
 sz,q,a,z=node
 ix=nodes;nodes+=1;tag=f'part{ix}'
 if sz<=limit or q<0 or b==0:
  term=expr(node)
  decl=f'''private theorem {tag} : Impossible (fast{n}) {A} {D} {b} :=
  sound ({term}) (by decide)
'''
  if sz>limit//2 and choose=='pilot':
   Path('Pilot.lean').write_text(f'import Fast{n}\nnamespace Erdos142Cover\n'+decl+'end Erdos142Cover\n'); print('pilot',sz);sys.exit()
  shards+=1
 else:
  x=gen(a,A&~(1<<q),D,b);y=gen(z,A,D|1<<q,b-1)
  decl=f'''private theorem {tag} : Impossible (fast{n}) {A} {D} {b} :=
  join (q:={q}) {x} {y}
'''
 defs.append(decl);return tag
name=gen(tree,(1<<n)-1,0,b)
if choose=='pilot':raise RuntimeError()
out=f'import Fast{n}\nnamespace Erdos142Cover\n'+''.join(defs)+f'''
theorem upper{n} : Set.IsAPOfLengthFree.maxCard 7 {n} ≤ {t-1} := by
  have h : ∀ H : Finset ℕ, H.card ≤ {b} → Hits (geo {n}) (2^{n}-1) 0 H → False := by
    rw [← fast{n}_eq]
    exact {name}
  exact Nat.le_of_lt_succ (upper_of_impossible (b:={t}) (by decide) (by decide) h)
end Erdos142Cover
#print axioms Erdos142Cover.upper{n}
'''
Path(f'Upper{n}.lean').write_text(out);print('shards',shards,'total',nodes,'source bytes',len(out.encode()))
