"""Restore the exact spectral witnesses and scalar input tables from this repository."""
import argparse
import base64
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
META=('frozen_manifest.json','cheb_adapt.json','riccati_path.json','transport_complete.json',
      'curvature_caps.json','physical_tube.json')
def digest(b):
    return hashlib.sha256(b).hexdigest()

def delta(a,last):
    prev=np.zeros_like(a,dtype='<u8')
    if last is not None:
        k=min(a.shape[-1],last.shape[-1])
        prev[...,:k]=last[...,:k].view('<u8')
    return prev

def encode(a,last):
    signed=(a.view('<u8')-delta(a,last)).view('<i8')
    zigzag=(signed.view('<u8')<<np.uint64(1))^(signed>>63).view('<u8')
    return zigzag.view(np.uint8).reshape(-1,8).T.copy().tobytes()

def decode(raw,shape,last):
    u=np.frombuffer(raw,dtype='u1').reshape(8,-1).T.copy().view('<u8').reshape(shape)
    offset=(u>>np.uint64(1))^(np.uint64(0)-(u&np.uint64(1)))
    return (delta(u,last)+offset).view('<i8')

def store_group(directory,name,data):
    compressed=lzma.compress(data)
    encoded=base64.b64encode(compressed)
    parts=[]
    for i in range(0,len(encoded),56000):
        part=encoded[i:i+56000]
        fname=name+'-%03d.txt'%(i//56000)
        (directory/fname).write_bytes(part)
        parts.append(dict(name=fname,sha256=digest(part),size=len(part)))
    return dict(raw_sha256=digest(data),raw_size=len(data),parts=parts)

def load_group(directory,info):
    items=[]
    for d in info['parts']:
        assert Path(d['name']).name==d['name']
        b=(directory/d['name']).read_bytes()
        assert len(b)==d['size'] and digest(b)==d['sha256']
        items.append(b)
    data=lzma.decompress(base64.b64decode(b''.join(items),validate=True))
    assert len(data)==info['raw_size'] and digest(data)==info['raw_sha256']
    return data

def pack(base,dest):
    dest.mkdir(parents=True,exist_ok=True)
    meta=[];parts=[]
    for n in META:
        data=(base/n).read_bytes()
        meta.append(dict(name=n,bytes=len(data),sha256=digest(data)))
        parts.append(data)
    manifest=store_group(dest,'metadata',b''.join(parts))
    manifest['tables']=meta
    groups=[]
    for start in range(46,227,8):
        raw=[]
        rows=[]
        prev={}
        for i in range(start,min(start+8,227)):
            p=base/'riccati_path_witnesses'/('s%03d.npz'%i)
            d=dict(index=i,archive_sha256=digest(p.read_bytes()),arrays={})
            with np.load(p) as f:
                for key in ('R','I'):
                    a=f[key].astype('<i8',copy=False)
                    raw.append(encode(a,prev.get(key)))
                    d['arrays'][key]=dict(shape=list(a.shape),sha256=digest(a.tobytes()))
                    prev[key]=a
            rows.append(d)
        info=store_group(dest,'witness-%03d'%start,b''.join(raw))
        info['rows']=rows
        groups.append(info)
    (dest/'index.json').write_bytes((json.dumps(dict(metadata=manifest,groups=groups),separators=(',',':'))+'\n').encode())
    print(len(groups),'groups;',len(list(dest.glob('*.txt'))),'text parts',flush=True)

def restore(dest,source,angular):
    idx=json.loads((source/'index.json').read_bytes())
    dest.mkdir(parents=True,exist_ok=True)
    if not (dest/'cheb_adapt.npz').is_file():
        subprocess.run([sys.executable,str(angular/'restore.py'),'--to',str(dest)],check=True)
    assert digest((dest/'cheb_adapt.npz').read_bytes())=='5214b90ff6d55b3d61fa6b2bbf5598cd3625f5f249a982c58680560b8da0cb62'
    def write_identical(path,data):
        if path.exists():
            assert path.read_bytes()==data,path
        else:
            tmp=path.with_suffix(path.suffix+'.partial')
            tmp.write_bytes(data)
            os.replace(tmp,path)
    inp=load_group(source,idx['metadata'])
    off=0
    assert [r['name'] for r in idx['metadata']['tables']]==list(META)
    for r in idx['metadata']['tables']:
        data=inp[off:off+r['bytes']]
        off+=r['bytes']
        assert digest(data)==r['sha256']
        write_identical(dest/r['name'],data)
    assert off==len(inp)
    files=dest/'riccati_path_witnesses'
    files.mkdir(exist_ok=True)
    seen=[]
    for group in idx['groups']:
        inp=load_group(source,group)
        off=0
        prev={}
        for row in group['rows']:
            arrays={}
            for key in ('R','I'):
                a=row['arrays'][key]
                count=8*int(np.prod(a['shape']))
                v=decode(inp[off:off+count],a['shape'],prev.get(key))
                off+=count
                assert digest(v.tobytes())==a['sha256']
                prev[key]=arrays[key]=v
            out=io.BytesIO()
            np.savez_compressed(out,**arrays)
            data=out.getvalue()
            assert digest(data)==row['archive_sha256'],('NumPy/zlib container bytes differ',row['index'])
            write_identical(files/('s%03d.npz'%row['index']),data)
            seen.append(row['index'])
        assert off==len(inp)
    assert seen==list(range(46,227))
    print('Reconstructed 181 original witness archives, the angle polynomial and the six metadata files.')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--to',type=Path,required=True)
    cli.add_argument('--data',type=Path,default=HERE/'WitnessData')
    cli.add_argument('--angular',type=Path,default=HERE.parent.parent/'AngularTrajectoryResidual')
    cli.add_argument('--pack-from',type=Path)
    args=cli.parse_args()
    if args.pack_from:
        pack(args.pack_from,args.to)
    else:
        restore(args.to,args.data,args.angular)
