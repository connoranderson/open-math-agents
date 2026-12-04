"""Find the intervals inside the 149/100 gap covered by the recorded witness widths."""
from pathlib import Path
import json
from verify import verify as verify_uniform
from verify_extensions import replay


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    directory = Path(__file__).resolve().parent
    data, widths = replay()
    widths.update(verify_uniform(json.loads((directory / "replay.json").read_text())))
    first = data["small_through"] + 1
    last = data["induction"]["start"] - 1
    feasible = []
    for count, width in widths:
        lo, hi = first - 1, min(last, count)
        limit = width**100
        if hi < first or hi**149 < limit:
            continue
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**149 < limit:
                lo = mid
            else:
                hi = mid
        feasible.append((hi, min(last, count)))
    intervals = []
    for left, right in sorted(feasible):
        if intervals and left <= intervals[-1][1] + 1:
            intervals[-1][1] = max(intervals[-1][1], right)
        else:
            intervals.append([left, right])
    covered = sum(right-left+1 for left, right in intervals)
    print(f"Fixed witness widths cover {covered:,} further cardinalities in {len(intervals)} intervals.")
    for left, right in intervals:
        print(f"{left:,} through {right:,}")


if __name__ == "__main__":
    main()
