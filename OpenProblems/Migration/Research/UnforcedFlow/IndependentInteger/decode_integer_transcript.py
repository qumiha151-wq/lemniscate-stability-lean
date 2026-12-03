"""Decode and authenticate the archived fixed-point residual transcript."""
from argparse import ArgumentParser
import base64
import hashlib
import json
import lzma
from pathlib import Path


def decode(folder, target):
    index = json.loads((folder/'transcript-index.json').read_bytes())
    chunks = []
    for r in index['chunks']:
        encoded = (folder/r['file']).read_bytes()
        if hashlib.sha256(encoded).hexdigest() != r['sha256']:
            raise ValueError('Hash mismatch: ' + r['file'])
        chunks.append(base64.b64decode(encoded, validate=True))
    payload = lzma.decompress(b''.join(chunks))
    if len(payload) != index['bytes'] or hashlib.sha256(payload).hexdigest() != index['sha256']:
        raise ValueError('The uncompressed transcript did not match its index.')
    target.write_bytes(payload)
    return index['sha256']


if __name__ == '__main__':
    p=ArgumentParser()
    p.add_argument('output',type=Path)
    p.add_argument('--folder',type=Path,default=Path(__file__).resolve().parent)
    a=p.parse_args()
    print(decode(a.folder, a.output))
