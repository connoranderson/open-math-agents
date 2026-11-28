"""Replay the five eliminated 12-pin restrictions at length 213."""
import itertools,subprocess,sys
from pathlib import Path
from generate import rows

N,K=213,45
domain=set(range(1,N+1))

def blocked(pins):
    out=set()
    for a,b in itertools.combinations(pins,2):
        out.update((2*a-b,2*b-a))
        if (a+b)%2==0:out.add((a+b)//2)
    return out&domain

def at_least(width):
    remaining=N-width
    if remaining<=203:return 45-41
    if remaining<=208:return 45-42
    if remaining<=211:return 45-43
    return 0

def side(pins,excluded,width,left):
    def visit(j,yes,no,used):
        if j==width:
            yield yes,no
            return
        x=j+1 if left else N-j
        lo=at_least(j+1)
        if x in yes:
            if used+1>=lo:yield from visit(j+1,yes,no,used+1)
        else:
            if x not in no and used+1>=lo and x not in blocked(yes):
                yield from visit(j+1,yes|{x},no,used+1)
            if used>=lo:yield from visit(j+1,yes,no|{x},used)
    yield from visit(0,pins,excluded,0)

def compact(pins,excluded):
    avail=domain-pins-excluded-blocked(pins)
    if len(avail)<=128:
        yield pins,excluded
        return
    pivot=max(avail,key=lambda x:len(blocked(pins|{x})&avail))
    yield from compact(pins|{pivot},excluded)
    yield from compact(pins,excluded|{pivot})

def cases(row):
    for p,q in side(set(row['fixed_in']),set(row['fixed_out']),16,False):
        for p2,q2 in side(p,q,12,True):
            yield from compact(p2,q2)

def run(row,executable):
    lines=[]
    for i,(p,q) in enumerate(cases(row)):
        lines.append(' '.join(map(str,[i,len(p),len(q),*sorted(p),*sorted(q)])))
    proc=subprocess.run([str(Path(executable).resolve()),'45'],input='\n'.join(lines)+'\n',
                        text=True,capture_output=True,check=True)
    answers=proc.stdout.splitlines()
    assert len(answers)==len(lines)
    calls=0
    for i,s in enumerate(answers):
        j,status,count=s.split()
        if int(j)!=i or status!='UNSAT':raise ValueError(s)
        calls+=int(count)
    return len(lines),calls

if __name__=='__main__':
    requested={int(x)for x in sys.argv[1:]}
    for row in rows():
        if (not requested and len(row['fixed_in'])==12) or row['id'] in requested:
            print(row['id'],*run(row,'./checker'),flush=True)
