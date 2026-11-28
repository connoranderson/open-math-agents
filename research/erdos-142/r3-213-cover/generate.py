"""Canonical assignments on the 27 end-and-center positions of [1,213]."""
import itertools,json

def free(A):
    return all(2*b-a not in A for a,b in itertools.combinations(sorted(A),2))

def rows():
    shells=[]
    for m in range(1024):
        if (m&3).bit_count()<2 or (m&31).bit_count()<3 or m.bit_count()<4:
            continue
        if free({j for j in range(10) if m>>j&1}):shells.append(m)
    assert len(shells)==12
    positions=set(range(1,11))|set(range(104,111))|set(range(204,214))
    i=0
    for l,r in itertools.combinations_with_replacement(shells,2):
        ends={j+1 for j in range(10) if l>>j&1}|{213-j for j in range(10) if r>>j&1}
        for z in range(128):
            reflected=int(f'{z:07b}'[::-1],2)
            if l==r and z>reflected:continue
            A=ends|{104+j for j in range(7) if z>>j&1}
            if free(A):
                yield dict(id=i,shell_masks=[l,r,z],fixed_in=sorted(A),fixed_out=sorted(positions-A))
                i+=1
    assert i==256

if __name__=='__main__':
    for r in rows():print(json.dumps(r,separators=(',',':')))
