"""Verify finite instances of the official residue case and all smaller first denominators."""
from collections import Counter
from hashlib import sha256
from itertools import count
from math import isqrt
import argparse

def primes_to(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound-p*p)//p + 1)
    return [p for p in range(bound + 1) if sieve[p]]

def factor(n, primes):
    factors = {}
    for q in primes:
        if q*q > n:
            break
        if n % q:
            continue
        power = 0
        while not n % q:
            n //= q
            power += 1
        factors[q] = power
    if n > 1:
        factors[n] = 1
    return factors

def divisors_of_square(factors):
    divs = [1]
    for q, power in factors.items():
        old = tuple(divs)
        term = 1
        for _ in range(2 * power):
            term *= q
            divs.extend(a * term for a in old)
    return divs

def first_solution(p, primes):
    for d in count(3, 4):
        x = (p + d) // 4
        m = p*x
        fs = factor(x, primes)
        fs[p] = fs.get(p, 0) + 1
        # The exact complementary divisor determines the second and third denominator.
        u = min((u for u in divisors_of_square(fs) if u < m and (m+u)%d == 0
                 and (m+(m*m)//u)%d == 0 and d*x < m+u), default=None)
        if u is None:
            continue
        y, z = (m+u)//d, (m+(m*m)//u)//d
        assert 0 < x < y < z and 4*x*y*z == p*(x*y + x*z + y*z)
        return x, y, z, d

def main(bound):
    primes = primes_to(isqrt(4*bound+1)+1)
    digest = sha256()
    by_displacement = Counter()
    worst = None
    checked = 0
    for p in range(121, bound+1, 120):
        if p%840 not in (1,121,169,289,361,529) or p%11 not in (1,2,3,4,5,6,9):
            continue
        if p%13 not in (1,2,3,4,5,7,9,10,12):
            continue
        if factor(p,primes) != {p:1}:
            continue
        if any(q%4 == 3 for n in (p+4,4*p+1) for q in factor(n,primes)):
            continue
        assert p%24 == 1 and (p+4)%5 == (4*p+1)%5 == 0
        x,y,z,d = first_solution(p, primes)
        by_displacement[d] += 1
        checked += 1
        digest.update(f"{p},{x},{y},{z}\n".encode("ascii"))
        if worst is None or d > worst[0]:
            worst = (d,p,x,y,z)
    print(f"Limit {bound}; verified {checked} strict solutions.")
    print("First numerator displacements", sorted(by_displacement.items()))
    print("First example at largest displacement", worst)
    print("SHA256 of p,x,y,z rows", digest.hexdigest())

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("bound", type=int, nargs="?", default=10_000_000)
    main(parser.parse_args().bound)
