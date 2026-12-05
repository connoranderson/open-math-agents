from convex_proof import *
from pathlib import Path
def expr(v):
 vars=['x '+str(i) for i in range(10)]+['p']
 plus_terms=[vars[i] for i,w in enumerate(v)for j in range(max(0,w))]
 minus_terms=[vars[i] for i,w in enumerate(v)for j in range(max(0,-w))]
 return '('+(' + '.join(plus_terms) or '0')+''.join(' - '+u for u in minus_terms)+')'
data=json.loads(Path('convex_witnesses.json').read_text())
src=['import Mathlib','namespace ConvexFiveDirections','noncomputable section','set_option maxHeartbeats 1000000']
src+=['structure Model where','  x : Fin 10 → ℝ','  p : ℝ']
for i,v in enumerate(C):src.append(f'  nc{i} : {expr(v)} ≠ 0')
for i,v in enumerate(S):src.append(f'  gap{i} : 0 < {expr(v)}')
src.extend(['variable (m : Model)','local notation "x" => m.x','local notation "p" => m.p'])
for i,ls in enumerate(W):
 src+=[f'def witness{i} : Prop :=']+['  '+ ' ∨ '.join(expr(v)+' = 0'for v in ls)]
def name(s):return 'node'+(s or 'Root')
def hstr(s):
 return ' '.join(f'(_e{i} : {expr(W[i][int(c)])} = 0)'for i,c in enumerate(s))
def call(s):
 return ' '.join([name(s),'m']+['_e'+str(i)for i in range(len(s))]+['_h'+str(i)for i in range(len(s),5)] if s not in data else [name(s),'m']+['_e'+str(i)for i in range(len(s))])
for k,(s,w)in enumerate(data.items()):
 kind,ix,A,B=w
 src += [f'private theorem {name(s)} {hstr(s)} : False := by']
 v=[f'_e{i}'for i,a in enumerate(A)if a]
 if kind=='c':
  src+=['  apply m.nc'+str(ix)]
 else:v +=[f'm.gap{i}'for i,b in enumerate(B)if b]
 src+=['  linarith only ['+', '.join(v)+']']
prefix={s[:t]for s in data for t in range(len(s))}
for s in sorted(prefix,key=lambda s:-len(s)):
 i=len(s); hs=' '.join(f'(_h{i} : witness{i} m)'for i in range(i,5))
 src +=[f'private theorem {name(s)} {hstr(s)} {hs} : False := by',
        f'  rcases _h{i} with '+' | '.join([f'_e{i}']*6)]
 for j in range(6):src.append('  · exact '+call(s+str(j)))
src += ['theorem good_quartet (m : Model) : ¬(witness0 m ∧ witness1 m ∧ witness2 m ∧ witness3 m ∧ witness4 m) :=','  fun ⟨h0,h1,h2,h3,h4⟩ => nodeRoot m h0 h1 h2 h3 h4','end','end ConvexFiveDirections','#print axioms ConvexFiveDirections.good_quartet']
Path('ConvexFiveDirections.lean').write_text('\n'.join(src)+'\n')
