from pathlib import Path
n=49;b=10
raw={sum(1<<x for x in {(a+j*d)%n for j in range(7)}):(a,d) for d in range(1,n) for a in range(n)}
edges=sorted(raw)
tab=sum(e<<(n*i) for i,e in enumerate(edges))
arg=sum((a+d*64)<<(12*i) for i,e in enumerate(edges) for a,d in [raw[e]])
m=len(edges)
fast=f'''import Cover

namespace Erdos142Cyclic

def edge49 (e : ℕ) := if e<{m} then (({hex(tab)} : ℕ) >>> (49*e)) % (2^49) else 127

private def ad (e : ℕ) := (({hex(arg)} : ℕ) >>> (12*e)) % 4096

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5000000 in
private lemma all_edges : ∀ e : Fin {m}, (ad e / 64 : ℕ) % 49 ≠ 0 ∧
    ∀ i : Fin 7, (edge49 e).testBit (((ad e % 64 : ℕ) + i.val*(ad e / 64))%49)=true := by decide

theorem edge_valid (e : ℕ) : ∃ a d : ZMod 49, d≠0 ∧
    ∀ i : Fin 7, (edge49 e).testBit (a+(i.val:ZMod 49)*d).val=true := by
  by_cases he : e<{m}
  · obtain ⟨hd,hi⟩ := all_edges ⟨e,he⟩
    refine ⟨((ad e % 64 : ℕ): ZMod 49), ((ad e / 64 : ℕ):ZMod 49), ?_, ?_⟩
    · exact fun h => hd (congrArg ZMod.val h)
    · intro i
      have h := hi i
      rw [← Nat.cast_mul, ← Nat.cast_add]
      exact h
  · refine ⟨0,1,by decide,?_⟩
    intro i
    rw [edge49, if_neg he]
    fin_cases i <;> decide

end Erdos142Cyclic
'''
Path('CyclicEdges.lean').write_text(fast)
src=iter(map(int,Path('cyc-49-37.tree').read_text().split()))
limit=220
def load(b):
 q=next(src)
 if q==-1:return(1,q,next(src),None)
 if q==-2:return (1,q,[next(src) for _ in range(b+1)],None)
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
  decl=f'''private theorem {tag} : Impossible (edge49) {A} {D} {b} :=
  sound ({term}) (by decide)
'''
  shards+=1
 else:
  x=gen(a,A&~(1<<q),D,b);y=gen(z,A,D|1<<q,b-1)
  decl=f'''private theorem {tag} : Impossible (edge49) {A} {D} {b} :=
  join (q:={q}) {x} {y}
'''
 defs.append(decl);return tag
name=gen(tree,(1<<49)-1,3,b)
out='import CyclicEdges\nopen Erdos142Cover\nnamespace Erdos142Cyclic\n'+''.join(defs)+f'\ntheorem normalized_impossible : Impossible edge49 (2^49-1) 3 10 := {name}\nend Erdos142Cyclic\n#print axioms Erdos142Cyclic.normalized_impossible\n'
Path('CyclicCheck.lean').write_text(out)
print(m,len(out))
