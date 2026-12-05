"""Check signed-source Git blobs and SHA256 digests, optionally against the parent repository."""
import hashlib
import subprocess
import sys
from pathlib import Path

base = "3bd5e2144f09cda79d5fd4a0afdce69fa564b103"
root = Path(__file__).resolve().parent
rows = (root/"inheritance.tsv").read_text().splitlines()
for row in rows:
    module, oid, rel, digest = row.split("\t")
    path = root/"inherited"/(module.replace(".","/")+".lean")
    data = path.read_bytes()
    header = ("blob "+str(len(data))+"\0").encode()
    if hashlib.sha1(header+data).hexdigest()!=oid or hashlib.sha256(data).hexdigest()!=digest:
        raise SystemExit("Source identity mismatch for "+module)
    if len(sys.argv)>1:
        frozen=subprocess.check_output(["git","-C",sys.argv[1],"show",base+":"+rel])
        if frozen!=data:
            raise SystemExit("Parent mismatch for "+module)
print(f"Verified all {len(rows)} inherited Git blobs and SHA256 digests.")
