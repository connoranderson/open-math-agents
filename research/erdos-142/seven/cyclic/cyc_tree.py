from pathlib import Path
import sys,time
n,target=map(int,sys.argv[1:3]);budget=n-target
edges=sorted({sum(1<<x for x in {(a+j*d)%n for j in range(7)}) for d in range(1,n) for a in range(n)})
out=[];stats=[0,0,0,0];started=time.time()
def solve(present,holes,b):
    stats[0]+=1
    if stats[0]%100000==0: print(stats,round(time.time()-started,1),flush=True)
    residual=[(e&~present,i) for i,e in enumerate(edges) if not e&holes]
    residual.sort(key=lambda z:z[0].bit_count())
    bits=0; pack=[]
    for u,i in residual:
        if not u:out.extend((-1,i));stats[2]+=1;return
        if not u&bits:
            bits|=u;pack.append(i)
            if len(pack)>b:out.extend((-2,*pack));stats[1]+=1;return
    if not residual:raise RuntimeError(('sat',n,target,present,holes))
    candidates=residual[0][0];point_score=[0]*n
    for u,i in residual:
        weight=[0,20000,999,21,11,5,3,3][u.bit_count()]
        v=u&candidates
        while v:
            z=v&-v;v-=z;point_score[z.bit_length()-1]+=weight
    q=max(range(n),key=lambda x:point_score[x])
    out.append(q);stats[3]+=1
    solve(present|(1<<q),holes,b)
    if b:solve(present,holes|(1<<q),b-1)
solve(0,3,budget-2)
print('done',n,target,stats,len(out),round(time.time()-started,2),flush=True)
Path(f'cyc-{n}-{target}.tree').write_text(' '.join(map(str,out)))
