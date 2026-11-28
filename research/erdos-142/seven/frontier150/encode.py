"""Encode a 112-element seven-term-AP-free subset of [150] with published interval bounds."""
from pathlib import Path
import sys

def encode(bounds, n=150, target=112):
    upper=dict(bounds)
    upper[n]=target
    variables=n
    prefix={}
    clauses=[]
    def emit(*lits):
        if any(x is True for x in lits):
            return
        row=tuple(sorted({x for x in lits if x is not False}))
        if not any(-x in row for x in row):
            clauses.append(row)
    def neg(lit):
        return not lit if isinstance(lit,bool) else -lit
    def ge(end,val):
        if val<=max(0,target-upper[n-end]):
            return True
        if val>min(target,upper[end]):
            return False
        return prefix[end,val]
    for end in range(n+1):
        for val in range(max(0,target-upper[n-end])+1,min(target,upper[end])+1):
            variables+=1
            prefix[end,val]=variables
    for end in range(1,n+1):
        for val in range(1,target+2):
            a=ge(end-1,val)
            b=ge(end-1,val-1)
            c=ge(end,val)
            # c iff a or (b and point end).
            emit(neg(a),c)
            emit(neg(b),-end,c)
            emit(neg(c),a,b)
            emit(neg(c),a,end)
            emit(neg(c),ge(end,val-1))
    for start in range(n):
        for end in range(start+1,n+1):
            cap=upper[end-start]
            for val in range(max(0,target-upper[n-end]),min(target,upper[end])+1):
                emit(neg(ge(end,val)),ge(start,val-cap))
    for diff in range(1,(n-1)//6+1):
        for first in range(1,n-6*diff+1):
            emit(*[-(first+j*diff) for j in range(7)])
    return variables, sorted(set(clauses))

if __name__=='__main__':
    upper=dict(tuple(map(int,s.split())) for s in Path(sys.argv[1]).read_text().splitlines())
    variables,clauses=encode(upper)
    print('p cnf',variables,len(clauses))
    for row in clauses:
        print(*row,0)
