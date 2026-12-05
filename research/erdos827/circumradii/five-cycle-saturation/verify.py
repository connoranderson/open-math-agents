"""Verify the upper bound on opposite-site witnesses of a five-cycle in the plane."""
import argparse
from itertools import combinations, product
from pathlib import Path
import shutil
import subprocess


def orbit(pattern):
    rotations = {pattern[i:] + pattern[:i] for i in range(5)}
    exchange = str.maketrans("23", "32")
    return rotations | {rotation[::-1].translate(exchange) for rotation in rotations}


def singular_program(pattern):
    """All polynomials belong to Q[a,b,c,d], with center coordinates z0=1."""
    centers = ["1", "a", "b", "c", "d"]
    sites = [f"({centers[i-1]}+{centers[i]})" for i in range(5)]
    products = [f"({centers[i-1]}*{centers[i]})" for i in range(5)]

    rows = []
    for i, kind in enumerate(map(int, pattern)):
        u, v, w, s, t = [centers[(i + j) % 5] for j in (-1, 0, 1, 2, 3)]
        m, n, l = f"({u}+{v})", f"({v}+{w})", f"({s}+{t})"
        k, p, q = f"({s}*{t})", f"({u}*{v})", f"({v}*{w})"
        equations = [
            f"({l}-{u}-{v}-{w})*({l}*{u}*{v}*{w}-({p}+{u}*{w}+{q})*{k})-{u}*{v}*{w}*{k}",
            f"{k}*({p}*{n}+{q}*{m}-{k}*({m}+{n}))+{l}*({k}^2-{p}*{q})",
            f"{k}*({u}^2+{k})*{n}-({u}^2*{q}+{k}^2)*{l}",
            f"{k}*({w}^2+{k})*{m}-({w}^2*{p}+{k}^2)*{l}",
        ]
        rows.append(equations[kind])

    guards = [f"({centers[i]}-{centers[j]})" for i in range(5) for j in range(i)]
    guards += sites + centers[1:]
    guards += [f"({products[i]}-{products[(i+2)%5]})" for i in range(5)]

    def direct(i, j):
        return f"({sites[i]}-{sites[j]})"

    def conjugate_numerator(i, j):
        return f"({sites[i]}*{products[j]}-{sites[j]}*{products[i]})"

    for a, b, c, d in combinations(range(5), 4):
        lhs = [direct(a, c), direct(b, d), conjugate_numerator(a, d), conjugate_numerator(b, c)]
        rhs = [conjugate_numerator(a, c), conjugate_numerator(b, d), direct(a, d), direct(b, c)]
        guards.append("(" + "*".join(lhs) + "-" + "*".join(rhs) + ")")

    return "\n".join([
        "ring R=0,(a,b,c,d),dp;",
        "ideal I=" + ",".join(rows) + ";",
        "ideal guards=" + ",".join(guards) + ";",
        "matrix T; ideal G=liftstd(I,T);",
        "matrix Irow[1][size(I)]=I;",
        "matrix Grow[1][size(G)]=G;",
        "matrix difference=Irow*T-Grow;",
        "int verified=(size(ideal(difference))==0);",
        "poly residueValue=1; poly dividendValue; int idx; int rounds;",
        "list divisionData; matrix quotients; ideal residual; matrix units; matrix evaluated;",
        "for(rounds=1;rounds<=8 && residueValue!=0 && verified;rounds++){",
        "  for(idx=1;idx<=size(guards) && residueValue!=0 && verified;idx++){",
        "    dividendValue=residueValue*guards[idx];",
        "    divisionData=division(ideal(dividendValue),G);",
        "    quotients=divisionData[1]; residual=divisionData[2]; units=divisionData[3];",
        "    evaluated=Grow*quotients;",
        "    verified=(units[1,1]==1 && dividendValue==evaluated[1,1]+residual[1]);",
        "    residueValue=residual[1];",
        "  }",
        "}",
        "if (verified && residueValue==0) { \"VERIFIED\"; }",
        "exit;",
    ]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default=shutil.which("Singular"))
    parser.add_argument("--pattern", help="Check a single assignment instead of all 1,024.")
    args = parser.parse_args()
    if not args.singular:
        parser.error("Singular is required. Set --singular to its executable path.")
    if args.pattern:
        if len(args.pattern) != 5 or set(args.pattern) - set("0123"):
            parser.error("A pattern must contain five digits between 0 and 3.")
        selected = [args.pattern]
    else:
        selected = ["".join(p) for p in product("0123", repeat=5)]
        selected = [p for p in selected if p == min(orbit(p))]
    total = 0
    for p in selected:
        result = subprocess.run([args.singular, "-q"], input=singular_program(p),
                                text=True, capture_output=True, check=True)
        if result.stdout.strip() != "VERIFIED" or result.stderr.strip():
            raise RuntimeError(f"Exact verification failed for {p}.\n{result.stdout}\n{result.stderr}")
        total += len(orbit(p))
    if not args.pattern:
        assert len(selected) == 120 and total == 1024
    print(f"Verified {len(selected)} representatives covering {total} assignments over Q.")


if __name__ == "__main__":
    main()
