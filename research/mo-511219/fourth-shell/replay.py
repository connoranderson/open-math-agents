"""Replay the fourth-shell source archive against its pinned Lean environment."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def checked(cmd, cwd, **options):
    return subprocess.check_output(cmd, cwd=cwd, text=True, **options).strip()


def source_check(src, manifest):
    for relative, expected in manifest["files"].items():
        path = src / relative
        if path.is_symlink() or digest(path) != expected:
            raise ValueError(f"Source hash mismatch: {relative}")
    actual = {p.relative_to(src).as_posix() for p in src.rglob("*") if p.is_file()}
    if actual != set(manifest["files"]) | {"manifest.json"}:
        raise ValueError("Archive file inventory does not match the manifest")


def compile_all(src, fc, cache, jobs, manifest):
    if checked(["git", "rev-parse", "HEAD"], fc) != manifest["formal_conjectures"]:
        raise ValueError("Unexpected formal-conjectures commit")
    for name in ("lake-manifest.json", "lean-toolchain"):
        if digest(fc / name) != manifest["pins"][name]:
            raise ValueError(f"Unexpected pinned configuration: {name}")
    lake_manifest = json.loads((fc / "lake-manifest.json").read_text())
    for package in lake_manifest["packages"]:
        if package["type"] != "git":
            raise ValueError(f"Unexpected dependency kind: {package['name']}")
        checkout = fc / ".lake/packages" / package["name"]
        if checked(["git", "rev-parse", "HEAD"], checkout) != package["rev"]:
            raise ValueError(f"Unexpected dependency commit: {package['name']}")
    mathlib = next(p for p in lake_manifest["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != manifest["mathlib"]:
        raise ValueError("Archive and Lake disagree about the Mathlib commit")
    clean_env = dict(os.environ)
    clean_env.pop("LEAN_PATH", None)
    version = checked(["lake", "env", "lean", "--version"], fc, env=clean_env)
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError(f"Unexpected Lean toolchain: {version}")
    paths = checked(["lake", "env", "printenv", "LEAN_PATH"], fc, env=clean_env)
    lean = checked(["lake", "env", "which", "lean"], fc, env=clean_env)
    env = clean_env | {"LEAN_PATH": str(cache) + os.pathsep + paths, "LEAN_NUM_THREADS": "1"}
    modules = manifest["modules"]
    keys, object_hashes = {}, {}
    cache.mkdir(parents=True, exist_ok=True)
    identity = [version, manifest["formal_conjectures"], manifest["mathlib"]]

    def build(m):
        info = modules[m]
        rel = Path(*m.split("."))
        source = src / rel.with_suffix(".lean")
        obj = cache / rel.with_suffix(".olean")
        tag = obj.with_suffix(".checked.json")
        obj.parent.mkdir(parents=True, exist_ok=True)
        key = sha(json.dumps([identity, digest(source), [(n, keys[n]) for n in info]],
                             separators=(",", ":")).encode())
        if tag.exists() and obj.exists():
            try:
                stamp = json.loads(tag.read_text())
            except (OSError, ValueError):
                stamp = {}
            if stamp.get("key") == key and stamp.get("object") == digest(obj):
                return key, stamp["object"], "Reused"
        proc = subprocess.run([lean, "-j1", "-R", str(src), "-o", str(obj), str(source)],
                              cwd=fc, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode or re.search(r"\b(?:sorryAx|warning:|error:)", proc.stdout):
            raise RuntimeError(f"{m}\n{proc.stdout}")
        if m == "FourthArchiveAudit":
            validate_audits(proc.stdout, manifest["audits"])
            print(proc.stdout.strip(), flush=True)
        objhash = digest(obj)
        pending = tag.with_suffix(".tmp")
        pending.write_text(json.dumps({"key": key, "object": objhash}) + "\n")
        pending.replace(tag)
        return key, objhash, "Checked"

    # Independent packages may compile concurrently. Rank-9/10 table batches are
    # elaborated in their own module so each completion is reusable after a stop.
    todo = set(modules)
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or active:
            ready = sorted(m for m in todo if all(n in keys for n in modules[m]))
            for m in ready[:jobs - len(active)]:
                active[pool.submit(build, m)] = m
                todo.remove(m)
            if not active:
                raise ValueError(f"Unresolved module dependency: {sorted(todo)}")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                m = active.pop(future)
                keys[m], object_hashes[m], action = future.result()
                print(f"{action} {len(keys)}/{len(modules)} {m}", flush=True)

    # Obtain a fresh axiom report even when the final .olean was already cached.
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import FourthArchiveAudit\nset_option format.width 200\n" +
                         "".join(f"#print axioms {n}\n" for n in manifest["audits"]))
        report = checked([lean, "-j1", str(audit)], fc, env=env)
    validate_audits(report, manifest["audits"])
    print(report, flush=True)
    return {"version": version, "module_count": len(modules), "audits": manifest["audits"],
            "archive_sha256": digest(src / "manifest.json")}


def validate_audits(text, names):
    reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text))
    allow = {"propext", "Classical.choice", "Quot.sound"}
    for n in names:
        used = {v.strip() for v in reports.get(n, "").split(",") if v.strip()}
        if not used or not used <= allow:
            raise ValueError(f"Missing or unexpected axioms for {n}: {reports.get(n)}")


def check_graph(src):
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "bfs"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(src / "fourth_small_polygons.cpp"), "-o", str(binary)], check=True)
        output = subprocess.check_output([binary, "3", "16"])
    if output != (src / "fourth-small-polygons.log").read_bytes():
        raise ValueError("Independent BFS disagrees with the archived exact table")
    return sha(output)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout", type=Path)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--cache", type=Path, help="Persistent replay cache outside the sources")
    ap.add_argument("--receipt", type=Path, help="Write a machine-readable result outside the sources")
    ap.add_argument("--bfs", action="store_true", help="Also compile and run the exhaustive C++ check")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    src = Path(__file__).resolve().parent
    for out in (args.cache, args.receipt):
        if out and out.resolve().is_relative_to(src):
            ap.error("Cache and receipt must be outside the source archive")
    manifest_path = src / "manifest.json"
    manifest_hash = digest(manifest_path)
    manifest = json.loads(manifest_path.read_text())
    source_check(src, manifest)
    with tempfile.TemporaryDirectory() as tmp:
        cache = (args.cache or Path(tmp)).resolve()
        cache.mkdir(parents=True, exist_ok=True)
        with (cache / ".replay.lock").open("ab") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            result = compile_all(src, args.checkout.resolve(), cache, args.jobs, manifest)
    result["graph_output_sha256"] = check_graph(src) if args.bfs else None
    source_check(src, manifest)
    if digest(manifest_path) != manifest_hash:
        raise ValueError("Archive sources changed during replay")
    if args.receipt:
        args.receipt.write_text(json.dumps(result, indent=2) + "\n")
    print(f"All {result['module_count']} proof modules passed.", flush=True)


if __name__ == "__main__":
    main()
