"""Reassemble the angle archive in the current working directory, and verify it."""
from hashlib import sha256
from pathlib import Path
import json
import os
import tempfile
import zipfile

source = Path(__file__).resolve().parent
name = "Migration-Angle-Inputs.zip"
expected = "f5a3838cc80a0fb3a9dc64c1c0b637158605fde638cdde34548a62be3702a6b0"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def recover():
    meta = json.loads((source / "segments.json").read_bytes())
    target = Path.cwd() / name
    require(meta["file"] == name and meta["sha256"] == expected, "Unexpected manifest")
    if target.exists():
        h = sha256()
        with target.open("rb") as f:
            for b in iter(lambda: f.read(1 << 20), b""):
                h.update(b)
        require(h.hexdigest() == expected, "Move the different existing archive first")
        print("Already verified", target)
        return
    path = None
    try:
        h = sha256()
        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as out:
            path = Path(out.name)
            for i, entry in enumerate(meta["parts"]):
                piece = f"{name}.{i:03d}"
                require(entry["file"] == piece, "Incorrect segment numbering")
                data = (source / piece).read_bytes()
                require(len(data) == entry["bytes"], "Size mismatch for " + piece)
                require(sha256(data).hexdigest() == entry["sha256"], "Checksum mismatch for " + piece)
                h.update(data)
                out.write(data)
            require(out.tell() == meta["bytes"], "Archive size mismatch")
        require(h.hexdigest() == expected, "Incorrect total hash")
        with zipfile.ZipFile(path) as z:
            require(z.testzip() is None, "Corrupt ZIP")
        os.link(path, target)
        print("Verified", target)
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


if __name__ == "__main__":
    recover()
