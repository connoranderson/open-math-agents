"""Emit all canonical boundary/center assignments as JSONL."""
import itertools
import json
import sys

N = 212
POSITIONS = set(range(1, 10)) | set(range(103, 111)) | set(range(204, 213))


def set_bits(mask, positions):
    return {value for i, value in enumerate(positions) if mask >> i & 1}


def free(points):
    return all((a + c) % 2 or (a + c) // 2 not in points
               for a, c in itertools.combinations(points, 2))


def shells():
    for mask in range(512):
        points = set_bits(mask, range(1, 10))
        if 1 in points and len(points & {1, 2, 3, 4}) >= 2 and len(points) >= 3 and free(points):
            yield mask, points


def cubes():
    ends = list(shells())
    centers = [(m, set_bits(m, range(103, 111))) for m in range(256)]
    centers = [(m, s) for m, s in centers if free(s)]
    index = 0
    for l, left in ends:
        for r, rpoints in ends:
            if r < l:
                continue
            right = {213 - i for i in rpoints}
            for c, mid in centers:
                if l == r and c > int(f"{c:08b}"[::-1], 2):
                    continue
                pins = left | mid | right
                if free(pins):
                    yield dict(N=N, K=44, chunk_id=index, shell_masks=[l, r, c],
                               fixed_in=sorted(pins), fixed_out=sorted(POSITIONS - pins))
                    index += 1


if __name__ == "__main__":
    all_cubes = list(cubes())
    if len(all_cubes) != 7316:
        sys.exit("unexpected number of completed canonical cubes")
    for cube in all_cubes:
        print(json.dumps(cube, separators=(",", ":")))
