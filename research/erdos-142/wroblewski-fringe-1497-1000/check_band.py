"""Replay two additional 149/100 rows immediately above the signed small band."""
import json
from pathlib import Path
from verify_fringe import verify

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    start=70841
    for row in json.loads(Path(__file__).with_name("band149.json").read_text()):
        count,length=verify(row)
        assert count>=start and length**100<=start**149
        print(f"149/100 from n = {start:,} through {count:,}, using {length:,} sites")
        start=count+1
    assert start==71347
