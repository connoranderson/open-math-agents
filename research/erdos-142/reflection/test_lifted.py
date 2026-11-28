from itertools import combinations
from pathlib import Path
import subprocess,tempfile,re
p=Path(__file__).resolve().parent
tested=0
def free(q,k):
    if not q:return True
    return not any(all(a+j*d in q for j in range(k)) for a in q for d in range(1,(max(q)-a)//(k-1)+1))
with tempfile.TemporaryDirectory(dir=p) as temp:
    for n in range(7,15):
        for k in range(3,6):
            for size in range(2,min(n//2,4)+1):
                masks=[]
                for pair in combinations(range(1,n//2+1),size):
                    full=set(pair)|{n+1-x for x in pair}
                    if free(full,k):masks.append(sum(1<<(x-1) for x in pair))
                if not masks:continue
                inputs=Path(temp)/'seeds.txt'
                inputs.write_text(''.join(str(m)+'\n' for m in masks))
                for drop in (0,1):
                    cores=set(masks) if not drop else {m^(1<<j) for m in masks for j in range(n//2) if m>>j&1}
                    D=n
                    t=2*(size-drop)+2
                    count=0
                    for m in cores:
                        q={x for x in range(1,n+1) if min(x,n+1-x)<=n//2 and m>>(min(x,n+1-x)-1)&1}
                        for add in combinations(set(range(max(q)-D,min(q)+D+1))-q,2):
                            b=q|set(add)
                            count+=max(b)-min(b)<=D and free(b,k)
                    run=subprocess.check_output([p/'lifted_cores',str(k),str(n),str(D),str(t),str(drop),inputs],text=True)
                    match=re.search(r'cores (\d+) target-size extensions (\d+)',run)
                    assert match and tuple(map(int,match.groups()))==(len(cores),count),(n,k,size,drop,count,run)
                    tested+=1
print('validated bounded-diameter enumerations against brute force:',tested)
