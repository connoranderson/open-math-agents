"""Verify that at least three quartets among seven points have four distinct radii."""
from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import gzip
import json
from verify_two import verify as verify_two

def verify(folder):
    (roots,reps,pool,five,six,quartets,perms,perm_number,transport,
     rows,relation,seeds,reason)=verify_two(folder/'two-quartets.json.gz')
    with gzip.open(folder/'three-quartets.json.gz','rt') as f:data=json.load(f)
    for name,(terms,target) in data['extra'].items():
        assert name not in seeds and len(set(target))==4 and set(target)<=set(range(7))
        accum=[0]*21
        for x,w in terms:
            assert 0<=x<210 and isinstance(w,int)
            accum=[a+w*b for a,b in zip(accum,rows[x])]
        assert accum==relation(*target,-1)
        seeds[name]=bytes(x for x,w in terms if w)
    table=defaultdict(list)
    # Enumerate assignments on a six-face with one uncovered quartet.
    stream=iter(data['partial_tree']);cuts=[reason(s) for s in data['six_leaves']]
    for root in roots:
        for hole in sorted(set(six)-set(five)):
            def visit(chosen,available):
                tag=next(stream)
                if tag==35:
                    assert not available
                    table[root,hole].append(bytes(sorted(chosen)))
                elif tag>=36:
                    assert tag-36<len(cuts) and cuts[tag-36]<=chosen
                else:
                    assert tag in available
                    for x in range(6*tag,6*tag+6):
                        visit(chosen|{x},available-{tag})
            visit(set(root),set(six)-set(five)-{hole})
    assert next(stream,None) is None
    root_set=set(roots)
    for s in pool:
        f=bytes(x for x in s if x//6 in five)
        if f in root_set:table[f,-1].append(s)
    normalize={}
    for r in roots:
        for pi,g in enumerate(perms):
            if g[5:]==(5,6):
                normalize[bytes(sorted(r.translate(transport(pi))))]=r,g
    final={}
    for word,ref in data['seven']:
        assert reason(ref)<=set(word)
        final[bytes(word)]=True
    faces=[tuple(x for x in range(7) if x!=i)+(i,) for i in range(7)]
    def inverse(f):return transport(perm_number[tuple(f.index(j) for j in range(7))])
    fq=[{q for q,s in enumerate(quartets) if f not in s} for f in range(7)]
    common={(f,g):sorted(fq[f]&fq[g]) for f in range(7) for g in range(7) if f!=g}
    tested=set()
    for r in reps:
        @cache
        def options(f,hole):
            face=faces[f]
            part=bytes(x for x in r if x//6 in fq[f]).translate(inverse(face))
            root,g=normalize[bytes(sorted(part))]
            t=tuple(face[j] for j in g)
            inner=inverse(t)[6*hole]//6 if hole>=0 else -1
            ans=[]
            for s in table[root,inner]:
                w=bytes(sorted(s.translate(transport(perm_number[t]))))
                assert {x//6 for x in w}==fq[f]-{hole}
                D={x//6:x for x in w}
                keys={j:bytes(D.get(q,255) for q in common[f,j]) for j in range(7) if j!=f}
                ans.append((w,keys))
            return ans
        for h,k in combinations(sorted(set(range(35))-fq[6]),2):
            # The holes share label 6. Deleting any other label in their union
            # leaves at most one uncovered quartet in the resulting six-face.
            needed=(set(quartets[h])|set(quartets[k]))-{6}
            dom={}
            for f in needed:
                missing=fq[f]&{h,k}
                assert len(missing)<=1
                dom[f]=options(f,next(iter(missing),-1))
            # Drop assignments that have no compatible partner on a shared
            # five-face. Remaining options are joined by exhaustive branching.
            def join(ds,chosen):
                if not ds:
                    w=bytes(sorted(set(r).union(*chosen)))
                    assert sorted(v//6 for v in w)==sorted(set(range(35))-{h,k})
                    assert w in final
                    tested.add(w)
                    return
                for f in ds:
                    for g in ds:
                        if f==g:continue
                        keys={v[1][f] for v in ds[g]}
                        ds[f]=[v for v in ds[f] if v[1][g] in keys]
                        if not ds[f]:return
                f=min(ds,key=lambda j:len(ds[j]))
                for word,keys in ds.pop(f):
                    new={j:[v for v in vs if v[1][f]==keys[j]] for j,vs in ds.items()}
                    if all(new.values()):
                        join(new,chosen+[word])
            join(dom,[])
    assert tested==set(final)
    print(f"Verified all {len(tested)} two-hole extensions using integer direction relations.")

if __name__=="__main__":
    verify(Path(__file__).resolve().parent)
