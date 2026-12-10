"""Compile and run the integer verifier for all normalized slopes in [0, 21]."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile


CASES = [
    (["0", "1118"], 156, 172),
    (["1118", "1125", "local"], 1, 1),
    (["1125", "4224"], 388, 388),
    (["4224", "9216"], 624, 624),
    (["9216", "15360"], 768, 768),
    (["15360", "21504"], 768, 768),
]


def replay(compiler: str, source: Path, directory: Path, flags: list[str]) -> dict:
    program = directory / "centered-check.exe"
    command = [compiler, *flags, "-ftrapv", str(source), "-o", str(program)]
    subprocess.run(command, check=True, capture_output=True)
    runs = []
    for arguments, leaves, tested in CASES:
        result = subprocess.run([str(program), *arguments], check=True, capture_output=True, text=True)
        expected = (
            f"numerator interval [{arguments[0]},{arguments[1]}]/1024 "
            f"boxes={leaves} tested={tested} unresolved=0"
        )
        if result.stdout.strip() != expected:
            raise RuntimeError(f"Unexpected output for {arguments}: {result.stdout!r}")
        runs.append({"arguments": arguments, "output": expected})
    return {"flags": flags + ["-ftrapv"], "runs": runs}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default=shutil.which("clang") or shutil.which("gcc") or "cc")
    parser.add_argument("--flags", action="append", help="repeat to compare more than one build")
    parser.add_argument("--receipt", type=Path)
    options = parser.parse_args()
    source = Path(__file__).resolve().with_name("enclose.c")
    modes = [shlex.split(flags) for flags in options.flags] if options.flags else [["-O3"], ["-O1"]]
    with tempfile.TemporaryDirectory() as temporary:
        records = [replay(options.cc, source, Path(temporary), mode) for mode in modes]
    receipt = {
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "compiler": Path(options.cc).name,
        "accepted_slope_cells": sum(item[1] for item in CASES),
        "unresolved_slope_cells": 0,
        "runs": records,
    }
    content = json.dumps(receipt, indent=2) + "\n"
    if options.receipt:
        options.receipt.write_bytes(content.encode("utf-8"))
    print(content)


if __name__ == "__main__":
    main()
