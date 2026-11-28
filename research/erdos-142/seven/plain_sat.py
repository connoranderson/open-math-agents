"""Emit an independent CNF for a 7-AP-free subset of [1,n] of size at least t."""
import argparse
import sys

def formula(n, t):
    holes = n - t
    at_least = lambda i, j: n + 1 + i * (holes + 2) + j
    clauses = [
        [-(a + j*d) for j in range(7)]
        for d in range(1, (n-1)//6 + 1)
        for a in range(1, n-6*d + 1)
    ]
    for i in range(n + 1):
        clauses.append([at_least(i, 0)])
        clauses.append([-at_least(i, holes + 1)])
    for i in range(1, n + 1):
        for j in range(holes + 1):
            clauses.append([-at_least(i-1, j), at_least(i, j)])
            clauses.append([i, -at_least(i-1, j), at_least(i, j+1)])
    return at_least(n, holes + 1), clauses

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("t", type=int)
    args = parser.parse_args()
    if not 0 <= args.t <= args.n:
        parser.error("expected 0 <= t <= n")
    count, clauses = formula(args.n, args.t)
    print("p cnf", count, len(clauses))
    for clause in clauses:
        print(*clause, 0)

if __name__ == "__main__":
    main()
