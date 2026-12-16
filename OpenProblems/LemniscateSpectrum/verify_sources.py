"""Check LF-normalized sources and project imports. For the proof run Lean."""
from pathlib import Path
from hashlib import sha256
import json
import re
here = Path(__file__).resolve().parent
report = json.loads((here / "verification.json").read_bytes())
project = "LemniscateSpectrum"
seen = set()
for entry in report["modules"]:
    name = entry["module"]
    path = here.joinpath(*name.split(".")).with_suffix(".lean")
    source = path.read_text(encoding="utf-8")
    if sha256(source.encode()).hexdigest() != entry["source_sha256"]:
        raise SystemExit(f"Source changed: {path.name}")
    imports = re.findall(r"^import (LemniscateSpectrum(?:\.\w+)*)$", source, re.M)
    if imports != entry["imports"] or not set(imports) <= seen or name in seen:
        raise SystemExit(f"Check imports of {name}")
    seen.add(name)
files = {project} | {project + "." + p.stem for p in (here/project).glob("*.lean")}
if seen != files or len(files) != 22:
    raise SystemExit("Unexpected set of Lean source files")
print(f"All {len(seen)} module hashes and direct project imports match.")
