"""Verify the reachable sources, not the proofs. Run the audit target with Lake."""
from pathlib import Path
from hashlib import sha256
import json
import re

here = Path(__file__).resolve().parent
root = here.parents[1]
report = json.loads((here / "verification.json").read_bytes())
seen = set()
graph = {}
for entry in report["modules"]:
    name = entry["module"]
    if not re.fullmatch(r"SolitonClassification(?:\.\w+)+", name):
        raise SystemExit(f"Unexpected module name {name}")
    path = root.joinpath(*name.split(".")).with_suffix(".lean")
    source = path.read_text(encoding="utf-8")
    if sha256(source.encode()).hexdigest() != entry["source_sha256"]:
        raise SystemExit(f"Source changed at {path.name}")
    imports = re.findall(r"^import (SolitonClassification(?:\.\w+)*)", source, re.M)
    if imports != entry["imports"] or not set(imports) <= seen or name in seen:
        raise SystemExit(f"Check imports of {name}")
    seen.add(name)
    graph[name] = imports
files = {"SolitonClassification.Contact." + p.stem
         for p in (root/"SolitonClassification"/"Contact").glob("*.lean")}
wanted = {"SolitonClassification.Contact.AxiomAudit"}
for name in reversed(graph):
    if name in wanted:
        wanted.update(graph[name])
if files != {k for k in seen if k.startswith("SolitonClassification.Contact.")}:
    raise SystemExit("Unexpected contact modules")
if wanted != seen or len(files) != 23 or len(seen) != 345:
    raise SystemExit("Unexpected set of reachable Lean sources")
for fn, digest in report["project_files"].items():
    if sha256((root/fn).read_text("utf-8").encode()).hexdigest() != digest:
        raise SystemExit(f"Project file changed at {fn}")
print(f"All {len(seen)} source hashes, project imports, and build configuration files match.")
