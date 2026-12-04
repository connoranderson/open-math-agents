"""Replay the shorter gap using the saved modular products and cropped layers."""
import json
from pathlib import Path
from verify_tail import verify


def replay():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder / "replay149.json").read_text())
    extra = json.loads((folder / "extensions149.json").read_text())
    through = data["small_through"]
    for index, row in enumerate(extra["small_rows"]):
        height, alphabet = row["high"], row["digits"]
        key = "extension" + str(index)
        assert row["n"] == through + 1 and row["end"] == len(height)*len(alphabet)
        data["integer"][key] = {"points":height,"source":"Extension of the 44-by-40 W234 product in a translated interval"}
        data["modular"][key] = {"m":row["modulus"], "points":alphabet}
        data["small_rows"].append(["digit", ["integer", key], key, 1, 0, max(alphabet)])
        through = row["end"]
    data["small_through"] = through
    data["rows"] = extra["large_rows"] + data["rows"]
    step = data["induction"]
    step["start"] = extra["large_start"]
    step["seed_end"] = step["start"] * step["count"]
    return data, verify(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    replay()
