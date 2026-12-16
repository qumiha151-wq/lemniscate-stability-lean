"""Check source hashes and imports. Run Lean separately to check the proof."""
from pathlib import Path
from hashlib import sha256
import json
import re
here = Path(__file__).resolve().parent
root = here.parents[1]
report = json.loads((here / "verification.json").read_bytes())
seen = set()
for entry in report["modules"]:
    name = entry["module"]
    path = root.joinpath(*name.split(".")).with_suffix(".lean")
    source = path.read_text(encoding="utf-8").strip() + "\n"
    if sha256(source.encode()).hexdigest() != entry["source_sha256"]:
        raise SystemExit(f"Source changed: {path.name}")
    imports = re.findall(r"^import (Migration(?:\.\w+)*)$", source, re.M)
    if imports != entry["imports"] or not set(imports) <= seen or name in seen:
        raise SystemExit(f"Check imports of {name}")
    seen.add(name)
files = {"Migration.Focus." + p.stem for p in (root/"Migration"/"Focus").glob("*.lean")}
if files != {k for k in seen if k.startswith("Migration.Focus.")} or len(files) != 18 or len(seen) != 38:
    raise SystemExit("Unexpected set of Lean sources for the phase spectrum")
print(f"All {len(seen)} module hashes and direct project imports match.")
