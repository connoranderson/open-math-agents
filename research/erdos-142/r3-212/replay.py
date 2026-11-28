"""Replay a complete Ergezer cube. Requires Python 3 and the compiled checker."""
import argparse
import itertools
import json
import subprocess
import time
from pathlib import Path

# Mehmet Ergezer, July 2026 dataset, CC BY 4.0:
# https://doi.org/10.5281/zenodo.21413746, residual_unknown112.jsonl.
PUBLISHED = {
    69631: ([1, 3, 4, 9, 11, 12, 16, 24, 25, 27, 48, 212],
            [22, 31, 52, 54, 55, 57, 63, 67, 68, 70, 75, 76, 91, 142]),
    75775: ([1, 3, 4, 9, 11, 12, 16, 24, 25, 48, 52, 212],
            [22, 27, 31, 54, 55, 57, 63, 67, 68, 70, 75, 76, 91, 142]),
    83967: ([1, 3, 4, 9, 11, 12, 16, 24, 27, 48, 52, 212],
            [22, 25, 31, 54, 55, 57, 63, 67, 68, 70, 75, 76, 91, 142]),
}
DOMAIN = set(range(1, 213))
BOUNDARY = set(range(198, 213))


def completions(pins):
    """Third points in progressions containing two different pinned values."""
    result = set()
    for a, b in itertools.combinations(pins, 2):
        result.update((2*a - b, 2*b - a))
        if (a + b) % 2 == 0:
            result.add((a + b) // 2)
    return result & DOMAIN


def compact(pins, excluded):
    """Split large instances until each search state fits in a 128-bit mask."""
    blocked = completions(pins)
    if blocked & pins:
        return
    free = DOMAIN - pins - excluded - blocked
    if len(free) <= 128:
        yield pins, excluded
        return
    pivot = min(free)
    yield from compact(pins | {pivot}, excluded)
    yield from compact(pins, excluded | {pivot})


def cover(pins, excluded):
    """All assignments on the last 15 points; reject direct progressions only."""
    for mask in range(1 << 15):
        tail = {x for x in BOUNDARY if mask >> (x - 198) & 1}
        if not pins & BOUNDARY <= tail or tail & excluded:
            continue
        yield from compact(pins | tail, excluded | (BOUNDARY - tail))


def run(checker, cube_id, pins, excluded):
    assert set(pins).isdisjoint(excluded)
    cases = list(cover(set(pins), set(excluded)))
    lines = []
    for i, (yes, no) in enumerate(cases):
        data = [i, len(yes), len(no), *sorted(yes), *sorted(no)]
        lines.append(" ".join(map(str, data)))

    start = time.monotonic()
    proc = subprocess.run([str(Path(checker).resolve()), "44"],
                          input="\n".join(lines) + "\n", text=True,
                          capture_output=True, check=True)
    rows = [line.split() for line in proc.stdout.splitlines()]
    if len(rows) != len(cases):
        raise ValueError("checker did not return a result for every case")
    for i, (idx, status, calls) in enumerate(rows):
        if int(idx) != i or status != "UNSAT" or int(calls) <= 0:
            raise ValueError(f"unexpected result: {idx} {status} {calls}")
    return dict(cube=cube_id, subcases=len(cases), status="UNSAT",
                recursive_calls=sum(int(row[2]) for row in rows),
                seconds=round(time.monotonic() - start, 3))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("cube", type=int)
    p.add_argument("--checker", default="./checker")
    p.add_argument("--jsonl", help="read a cube from Ergezer's benchmark")
    args = p.parse_args()
    if args.jsonl:
        with open(args.jsonl) as f:
            matches = [row for row in map(json.loads, f) if row["chunk_id"] == args.cube]
        if len(matches) != 1:
            p.error("expected exactly one matching published cube")
        row = matches[0]
        if row["N"] != 212 or row["K"] != 44:
            p.error("checker supports N=212,K=44")
        pins, excluded = row["fixed_in"], row["fixed_out"]
    else:
        pins, excluded = PUBLISHED[args.cube]
    print(json.dumps(run(args.checker, args.cube, pins, excluded)))
