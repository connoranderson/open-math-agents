"""Prove that at least two of the 35 quartets have distinct circumradii.

Run python3 verify_two.py next to two-quartets.json.gz. Only the standard
library is required. Every exclusion is checked by integer addition.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json

def verify(path):
    if not __debug__:
        raise RuntimeError("Run this checker with assertions enabled.")
    with gzip.open(path, "rt") as f:
        data = json.load(f)
    labels = range(7)
    edges = list(combinations(labels, 2))
    edge_number = {e: i for i, e in enumerate(edges)}
    quartets = list(combinations(labels, 4))
    cells = [(q, p) for q in quartets for p in combinations(q, 2)]
    cell_number = {c: i for i, c in enumerate(cells)}
    perms = list(permutations(labels))
    perm_number = {p: i for i, p in enumerate(perms)}

    def relation(a, b, c, d, sign):
        v = [0] * 21
        for x, y, w in ((a,c,1), (a,d,sign), (b,c,-1), (b,d,-sign)):
            v[edge_number[tuple(sorted((x,y)))]] += w
        return v

    rows = []
    for q, (a,b) in cells:
        c,d = [x for x in q if x not in (a,b)]
        rows.append(relation(a,b,c,d,1))
    seeds = {}
    for name, terms, target in data["seeds"]:
        assert name not in seeds and len(target)==len(set(target))==4
        assert all(x in labels for x in target)
        total = [0] * 21
        for cell, weight in terms:
            assert 0<=cell<210 and isinstance(weight,int)
            for i,x in enumerate(rows[cell]):
                total[i] += weight*x
        assert total == relation(*target,-1)
        seeds[name] = bytes(cell for cell,weight in terms if weight)

    @cache
    def transport(pi):
        assert 0<=pi<len(perms)
        p = perms[pi]
        def image(values):
            return tuple(sorted(p[x] for x in values))
        return bytes(cell_number[image(q),image(pair)] for q,pair in cells)+bytes(range(210,256))

    def reason(ref):
        name,pi = ref
        return set(seeds[name].translate(transport(pi)))

    def group(last):
        return [transport(i) for i,p in enumerate(perms) if p[last:]==tuple(range(last,7))]

    def orbit(patterns, symmetries):
        return {bytes(sorted(p.translate(t))) for p in patterns for t in symmetries}

    def pattern(values, coordinates):
        assert sorted(x//6 for x in values)==coordinates
        assert all(0<=x<210 for x in values)
        return bytes(sorted(values))

    # Every assignment on five vertices is carried to one of the listed roots.
    five = [i for i,q in enumerate(quartets) if max(q)<5]
    six = [i for i,q in enumerate(quartets) if max(q)<6]
    roots = [pattern(s,five) for s in data["five"]]
    assert len(orbit(roots,group(5)))==6**5
    reps = [pattern(s,six) for s in data["six"]]
    pool = orbit(reps,group(6))

    # Each rooted search branches on all six alternatives, presents a geometric
    # contradiction, or reaches a complete six-point assignment in the pool.
    exclusions = [reason(ref) for ref in data["six_leaves"]]
    stream = iter(data["six_tree"])
    terminals = 0
    def inspect(chosen, available):
        nonlocal terminals
        tag = next(stream)
        if tag==35:
            assert not available and bytes(sorted(chosen)) in pool
            terminals += 1
        elif tag>=36:
            assert tag-36<len(exclusions) and exclusions[tag-36]<=chosen
        else:
            assert tag in available
            for x in range(6*tag,6*tag+6):
                inspect(chosen|{x},available-{tag})
    for root in roots:
        inspect(set(root),set(six)-set(five))
    assert next(stream,None) is None

    # Renumber so that the exceptional quartet contains vertex 6. Its other
    # three vertices, and vertex 6 itself, index four fully covered six-faces.
    faces = [tuple(x for x in labels if x!=i)+(i,) for i in labels]
    embed = [transport(perm_number[f]) for f in faces]
    inverse = [transport(perm_number[tuple(f.index(x) for x in labels)]) for f in faces]
    face_quartets = [[q for q,v in enumerate(quartets) if i not in v] for i in labels]
    overlap = {(i,j): [k for k,q in enumerate(face_quartets[i]) if j not in quartets[q]]
               for i in labels for j in labels if i!=j}
    def intersection(pattern,i,j):
        return bytes(pattern[k] for k in overlap[i,j])
    by_overlap = defaultdict(list)
    for s in pool:
        by_overlap[intersection(s,6,5)].append(s)
    final = {}
    for ref,s in data["seven_leaves"]:
        assert reason(ref)<=set(s)
        final[bytes(sorted(s))] = True
    tested = set()
    for root in reps:
        candidates = [[s.translate(embed[i]) for s in
                       by_overlap[intersection(root,6,i).translate(inverse[i])]]
                      for i in range(6)]
        for i,j,k in combinations(range(6),3):
            middle,last = defaultdict(list),defaultdict(list)
            for s in candidates[j]:
                middle[intersection(s,j,i)].append((intersection(s,j,k),s))
            for s in candidates[k]:
                last[intersection(s,k,i),intersection(s,k,j)].append(s)
            for s in candidates[i]:
                for jk,t in middle[intersection(s,i,j)]:
                    for u in last[intersection(s,i,k),jk]:
                        full = bytes(sorted(set(root).union(s,t,u)))
                        hole = (i,j,k,6)
                        assert sorted(x//6 for x in full)==[h for h,q in enumerate(quartets) if q!=hole]
                        assert full in final
                        tested.add(full)
    assert set(final)==tested
    print(f"Verified {len(roots)} five-point representatives, {terminals} terminal six-point assignments, "
          f"{len(reps)} six-point representatives, {len(pool)} labelled six-point patterns, "
          f"and the exclusion of all {len(tested)} possible seven-point extensions.")

    return (roots,reps,pool,five,six,quartets,perms,perm_number,transport,
            rows,relation,seeds,reason)

if __name__=="__main__":
    verify(Path(__file__).with_name("two-quartets.json.gz"))
