"""Verify hashes and imports of the reachable sources. Run the audit target with Lake."""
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
    imports = re.findall(r"^(?:public )?import (SolitonClassification(?:\.\w+)*)", source, re.M)
    if imports != entry["imports"] or not set(imports) <= seen or name in seen:
        raise SystemExit(f"Check imports of {name}")
    seen.add(name)
    graph[name] = imports
files = {"SolitonClassification.ImageRigidity." + p.stem
         for p in (root/"SolitonClassification"/"ImageRigidity").glob("*.lean")}
wanted = {"SolitonClassification.ImageRigidity.Audit"}
for name in reversed(graph):
    if name in wanted:
        wanted.update(graph[name])
if files != {k for k in seen if k.startswith("SolitonClassification.ImageRigidity.")}:
    raise SystemExit("Unexpected image rigidity modules")
if wanted != seen or len(files) != 7 or len(seen) != 16:
    raise SystemExit("Unexpected set of reachable Lean sources")
for fn, digest in report["project_files"].items():
    if sha256((root/fn).read_text("utf-8").encode()).hexdigest() != digest:
        raise SystemExit(f"Project file changed at {fn}")
print(f"All {len(seen)} source hashes, project imports, and build configuration files match.")
