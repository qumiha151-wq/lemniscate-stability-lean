"""Decode the exact integer Fourier--Chebyshev path from the published text chunks."""
from pathlib import Path
import base64
import hashlib
import json
import lzma
import sys
import numpy as np
ROOT=Path(__file__).resolve().parent
def hashbytes(b):return hashlib.sha256(b).hexdigest()
def delta(a,b,enc):
    old=np.zeros_like(a,dtype=np.uint64)
    if b is not None:
        n=min(a.shape[1],b.shape[1]);old[:,:n]=b[:,:n].view(np.uint64)
    if enc:
        diff=(a.view(np.uint64)-old).view(np.int64)
        u=(diff.view(np.uint64)<<np.uint64(1))^(diff>>63).view(np.uint64)
        return u.astype('<u8',copy=False).view(np.uint8).reshape(-1,8).T.copy().tobytes()
    raw=a.view(np.uint64);sgn=np.uint64(0)-(raw&np.uint64(1))
    return (old+((raw>>1)^sgn)).view(np.int64)
def encode(fpath,dest):
    ref=np.load(fpath);meta=json.loads(fpath.with_suffix('.json').read_bytes());n=meta['slices']
    children=[];archive={};batch=7
    for start in range(0,n,batch):
        chunks=[];last={}
        for i in range(start,min(n,start+batch)):
            for ch in ('r','i','s'):
                name=ch+str(i);a=ref[name]
                if ch=='s':b=a.astype('<f8').tobytes()
                else:b=delta(a,last.get(ch),True);last[ch]=a
                original=a.astype('<f8' if ch=='s' else '<i8').tobytes()
                archive[name]=dict(shape=list(a.shape),sha256=hashbytes(original))
                chunks.append(b)
        packed=lzma.compress(b''.join(chunks),format=lzma.FORMAT_XZ,preset=4)
        name=f'path-{start:03}-{min(n,start+batch)-1:03}.b85'
        text=base64.b85encode(packed)
        buf=b'\n'.join(text[j:j+100] for j in range(0,len(text),100))+b'\n'
        (dest/name).write_bytes(buf)
        children.append(dict(start=start,stop=min(n,start+batch),file=name,sha256=hashbytes(buf)))
    record=dict(archive_sha256=hashbytes(fpath.read_bytes()),chunks=children,arrays=archive)
    (dest/'path-index.json').write_text(json.dumps(record,indent=2)+'\n')
def decode(root,out):
    rec=json.loads((root/'path-index.json').read_bytes());arrays={}
    for row in rec['chunks']:
        b=(root/row['file']).read_bytes()
        if hashbytes(b)!=row['sha256']:raise ValueError('changed path chunk '+row['file'])
        raw=memoryview(lzma.decompress(base64.b85decode(b''.join(b.splitlines()))));offset=0;last={}
        for i in range(row['start'],row['stop']):
            for ch in ('r','i','s'):
                name=ch+str(i);inf=rec['arrays'][name];sh=tuple(inf['shape']);n=int(np.prod(sh));block=raw[offset:offset+8*n];offset+=8*n
                if ch=='s':a=np.frombuffer(block,dtype='<f8').reshape(sh)
                else:
                    z=np.frombuffer(block,dtype=np.uint8).reshape(8,n).T.copy().view('<u8').reshape(sh)
                    a=delta(z,last.get(ch),False);last[ch]=a
                if hashbytes(a.astype('<f8' if ch=='s' else '<i8').tobytes())!=inf['sha256']:raise ValueError('changed coefficient array '+name)
                arrays[name]=a
        if offset!=len(raw):raise ValueError('trailing path chunk bytes')
    np.savez_compressed(out,**arrays)
    return hashbytes(out.read_bytes())==rec['archive_sha256']
if __name__=='__main__':
    out=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'cheb_adapt.npz'
    ok=decode(ROOT,out)
    print('Each array reproduces its SHA-256. Original ZIP bytes match:',ok)

