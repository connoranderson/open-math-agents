"""Generate a bounded Lean theorem from compact, untrusted integer certificates."""
from pathlib import Path
from math import isqrt
import argparse
from check_residues import factor, first_solution, primes_to

def allowed(p):
    return p % 840 in (1,121,169,289,361,529) and p % 11 in (1,2,3,4,5,6,9) and p % 13 in (1,2,3,4,5,7,9,10,12)

def evidence(p, primes):
    if p == 1:
        return 0
    factors = factor(p, primes)
    if factors != {p:1}:
        return 2 * min(factors)
    for tested in [p+4,4*p+1]:
        for q in factor(tested, primes):
            if q%4 == 3:
                return 2*q
    x,y,z,d = first_solution(p, primes)
    u = d*y-p*x
    assert 0 <= d < 64 and u > 0
    assert d*z-p*x == (p*x)**2//u
    return 128*u+2*d+1

HEADER = "namespace EgyptianCertificate\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n"

def combine(intervals,terms):
    while len(intervals)>1:
        new = []
        for i in range(0,len(intervals),2):
            if i+1 == len(intervals):
                new.append(intervals[i])
                continue
            a,start,l = intervals[i]
            b,follow,r = intervals[i+1]
            assert follow == start+l
            label = f"cover_{start}_{l+r}"
            new.append((label,start,l+r))
            terms.append(f"private theorem {label} : Confirmed {start} {l+r} := join (a:={start}) (m:={l}) (n:={r}) {a} {b}\n")
        intervals = new
    return intervals[0]

def build(bound, block_size, out):
    primes = primes_to(isqrt(4*bound+1)+1)
    records = []
    limit = (bound-1)//120 + 1
    for i, start in enumerate(range(0, limit, block_size)):
        end = min(start+block_size,limit)
        words = [evidence(120*k+1,primes) for k in range(start,end) if allowed(120*k+1)]
        assert all(0 <= w < 2**64 for w in words)
        value = sum(w << (64*j) for j,w in enumerate(words))
        label = f"block_{i}"

        records.append(((label,start,end-start),f"private theorem {label} : Confirmed {start} {end-start} :=\n  sound _ _ 0x{value:x} (by decide +kernel)\n"))
    intervals, terms, imports = [], [], []
    for offset in range(0,len(records),16):
        block = records[offset:offset+16]
        proof_texts = [text for _,text in block]
        top,start,width = combine([interval for interval,_ in block],proof_texts)
        shard = f"FiniteChunk{offset//16:04d}"
        label = f"segment_{start}"
        proof_texts.append(f"theorem {label} : Confirmed {start} {width} := {top}\n")
        (out.parent / (shard+".lean")).write_text("import CoreCheck\n"+HEADER+"\n".join(proof_texts)+"\nend EgyptianCertificate\n")
        intervals.append((label,start,width))
        imports.append("import "+shard)
    top,start,width = combine(intervals,terms)
    theorem = f"""theorem finite_residue_case (p : ℕ) (hp : p.Prime) (hbound : p ≤ {bound})
    (h24 : p%24 = 1) (h5 : 5 ∣ p+4) (h840 : p%840=1 ∨ p%840=121 ∨ p%840=169 ∨ p%840=289 ∨ p%840=361 ∨ p%840=529)
    (h11 : p%11=1 ∨ p%11=2 ∨ p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=6 ∨ p%11=9)
    (h13 : p%13=1 ∨ p%13=2 ∨ p%13=3 ∨ p%13=4 ∨ p%13=5 ∨ p%13=7 ∨ p%13=9 ∨ p%13=10 ∨ p%13=12)
    (hf : ∀ q : ℕ, q ∣ p+4 → q%4 ≠ 3) (hg : ∀ q : ℕ, q ∣ 4*p+1 → q%4 ≠ 3) : Solved p := by
  have he : 120*(p/120)+1=p := by omega
  have ha : allowed p = true := by
    simpa only [allowed, Bool.and_eq_true, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq] using And.intro (And.intro h840 h11) h13
  have hh := solved_of_confirmed (i:=p/120) {top} (by omega) (by omega)
  rw [he] at hh
  exact hh ⟨hp,ha,hf,hg⟩

end EgyptianCertificate
#print axioms EgyptianCertificate.finite_residue_case
"""
    out.write_text("import Certificate\n"+"\n".join(imports)+"\n"+HEADER+"\n".join(terms)+"\n"+theorem)
    print(f"Generated {len(imports)} kernel-checkable segments for p ≤ {bound}.",flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("bound",type=int)
    parser.add_argument("output",type=Path)
    parser.add_argument("--block-size",type=int,default=256)
    args = parser.parse_args()
    build(args.bound,args.block_size,args.output)
