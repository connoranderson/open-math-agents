"""Check the finite point sets from both replay files by directly enumerating pairs."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    folder = Path(__file__).resolve().parent
    sets = set()
    for name in ("replay.json", "replay149.json"):
        data = json.loads((folder / name).read_text())
        sets.update(tuple(row["points"]) for row in data["integer"].values())
    extra = json.loads((folder / "extensions149.json").read_text())
    sets.update(tuple(row["high"]) for row in extra["small_rows"])
    payload = "".join(" ".join(map(str, row)) + "\n" for row in sorted(sets))
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "check_pairs"
        subprocess.run(["c++", "-std=c++17", "-O3", str(folder / "check_pairs.cpp"),
                        "-o", str(binary)], check=True)
        subprocess.run([str(binary)], input=payload, text=True, check=True)


if __name__ == "__main__":
    main()
