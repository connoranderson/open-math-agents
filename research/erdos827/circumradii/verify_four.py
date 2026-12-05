"""Verify the finite direction contradiction, using plain Python and exact integers.

Run with python3 verify_four.py from the proof archive. The inputs are a gzip
file containing geometric seeds and derived clauses, stored beside this script.
"""
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json

def verify(path):
    with gzip.open(path,'rt') as f:
        data=json.load(f)
    points=range(7)
    edges=list(combinations(points,2))
    edge_id={p:i for i,p in enumerate(edges)}
    quartets=list(combinations(points,4))
    cells=[(q,p) for q in quartets for p in combinations(q,2)]
    cell_id={v:i for i,v in enumerate(cells)}
    bijections=list(permutations(points))
    def row(a,b,c,d,orientation):
        ans=[0]*len(edges)
        for u,v,weight in ((a,c,1),(a,d,orientation),(b,c,-1),(b,d,-orientation)):
            ans[edge_id[tuple(sorted((u,v)))]]+=weight
        return ans
    positive=[]
    for q,(a,b) in cells:
        c,d=[v for v in q if v not in (a,b)]
        positive.append(row(a,b,c,d,1))
    clauses={}
    for name,premises,target in data['seeds']:
        assert name not in clauses and len(set(target))==4
        assert set(target)<=set(points)
        total=[0]*len(edges)
        for i,weight in premises:
            assert 0<=i<210 and isinstance(weight,int)
            for j,r in enumerate(positive[i]):
                total[j]+=weight*r
        assert total==row(*target,-1),name
        clauses[name]=frozenset(i for i,w in premises if w)
    def image(ref):
        name,k=ref
        assert 0<=k<len(bijections)
        f=bijections[k]
        return {cell_id[tuple(sorted(f[v] for v in cells[i][0])),
                         tuple(sorted(f[v] for v in cells[i][1]))] for i in clauses[name]}
    for name,witnesses,kind,*args in data['events']:
        assert name not in clauses
        S=frozenset(witnesses)
        assert all(0<=i<210 for i in S)
        if kind=='alias':
            assert len(args)==1 and image(args[0])<=S
        else:
            assert kind=='split'
            q,refs=args
            assert 0<=q<35 and len(refs)==6
            for j,ref in enumerate(refs):
                assert image(ref)<=S|{q*6+j},(name,q,j)
        clauses[name]=S
    assert clauses['excluded']==frozenset()
    print(f"Verified {len(data['seeds'])} integer relations and {len(data['events'])} deductions.")
if __name__=='__main__':
    verify(Path(__file__).with_name('four-directions.json.gz'))
