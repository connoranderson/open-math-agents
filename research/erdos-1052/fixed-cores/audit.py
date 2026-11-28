"""Invert the product of distinct odd-prime factors (p + 1) / p.

Run in an environment with GNU coreutils (factor, or gfactor on macOS).
"""
import json
import shutil
import subprocess
from collections import Counter
from functools import lru_cache
from math import prod

FACTOR = shutil.which("gfactor") or shutil.which("factor")
if FACTOR is None:
    raise SystemExit("Install GNU coreutils to run this audit.")


@lru_cache(maxsize=None)
def factors(value):
    assert value > 0
    output = subprocess.check_output([FACTOR, str(value)], text=True)
    return Counter(map(int, output.split(":", 1)[1].split()))


def complete(exponent, core, core_factors):
    base = (1 << exponent) * core
    seed = (1 << exponent) + 1
    shifted = [1 + p ** e for p, e in core_factors.items()]
    numerator = seed * prod(shifted)

    # Signed prime valuations of (2*base)/numerator.
    valuations = Counter(core_factors)
    valuations[2] += exponent + 1
    valuations.subtract(factors(seed))
    for term in shifted:
        valuations.subtract(factors(term))

    chosen = []
    while any(valuations.values()):
        denominator = [p for p, e in valuations.items() if e < 0]
        if not denominator or 2 in denominator:
            return None

        # The largest chosen prime cannot divide any chosen prime's successor.
        prime = max(denominator)
        if prime > numerator or prime in core_factors or valuations[prime] != -1:
            return None
        if chosen and chosen[-1] <= prime:
            return None
        chosen.append(prime)
        valuations[prime] += 1
        valuations.subtract(factors(prime + 1))

    if len(chosen) < 4:
        return None
    assert all(3 <= p <= numerator and base % p != 0 for p in chosen)
    assert numerator * prod(p + 1 for p in chosen) == 2 * base * prod(chosen)
    return chosen


def audit():
    cores = 0
    checked = 0
    completions = []
    for core in range(1, 10001, 2):
        core_factors = factors(core)
        if any(e < 2 for e in core_factors.values()):
            continue
        cores += 1
        for exponent in range(5, 101):
            checked += 1
            primes = complete(exponent, core, core_factors)
            if primes is not None:
                mersenne = [p for p in primes if ((p + 1) & p) == 0]
                completions.append(dict(c=core, a=exponent, S=primes, M=mersenne))
    return dict(cores=cores, exponents=[5, 100], pairs=checked, completions=completions)


if __name__ == "__main__":
    print(json.dumps(audit()))
