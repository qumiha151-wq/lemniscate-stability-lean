"""Collect or replay the frozen integer square witnesses against both physical half-rows."""
import argparse
import base64
from fractions import Fraction
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
import numpy as np
from early_square import replay

here=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_bytes())

def record_packet(directory,angles,rows,target):
    entries=[]
    for i in range(46):
        rec=load(directory/f"exact{i:03}.json")
        assert rec["source"]==i
        witness=directory/f"w{i:03}.npz"
        assert sha(witness)==rec["witness_sha256"]
        entries.append({k:rec[k] for k in ("source","clock","B","witness_denominator","witness_sha256","envelope","exact_mass","exact_room")}
            | {"witness_base85":base64.b85encode(witness.read_bytes()).decode("ascii")})
    doc=dict(frozen_manifest_sha256=sha(angles/"frozen_manifest.json"),row_table_sha256=sha(rows),entries=entries)
    target.write_text(json.dumps(doc,separators=(",",":"))+"\n",encoding="utf8")

def verify(packet,angles,rows,indices):
    doc=load(packet);manifest=angles/"frozen_manifest.json"
    pin="1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773"
    assert doc["frozen_manifest_sha256"]==sha(manifest)==pin and doc["row_table_sha256"]==sha(rows)
    pins={x["path"]:x["sha256"] for x in load(manifest)["files"]}
    for n in ("cheb_adapt.npz","cheb_adapt.json","riccati_path.json"):assert sha(angles/n)==pins[n]
    data=[[int(x) for x in re.findall(r"\d+",s)] for s in rows.read_text("utf8").splitlines() if s.startswith("  ⟨")]
    assert len(data)==454 and [r["source"] for r in doc["entries"]]==list(range(46))
    scale=2**48
    def limit(r):
        k,w,dk,dw,_=r
        return Fraction(29*(k+dk)**4+8*(w+dw)**2*scale**2,16*scale**4)
    den=load(angles/"cheb_adapt.json")["spatial_scale"];schedule=load(angles/"riccati_path.json")["rows"]
    with np.load(angles/"cheb_adapt.npz",allow_pickle=False) as inputs:
        for i in indices:
            r=doc["entries"][i];z=base64.b85decode(r["witness_base85"])
            assert hashlib.sha256(z).hexdigest()==r["witness_sha256"] and r["witness_denominator"]==2**34
            c=Fraction(schedule[i]["root_den"],schedule[i]["root_num"]);B=Fraction(*r["B"])
            assert c==Fraction(*r["clock"])
            with np.load(BytesIO(z),allow_pickle=False) as H:
                result,_=replay(inputs[f"r{i}"],inputs[f"i{i}"],c.denominator,c.numerator,den,B,H["R"],H["I"])
            E=min(map(limit,data[2*i:2*i+2]));margin=E-B-result
            assert E==Fraction(*r["envelope"]) and result==Fraction(*r["exact_mass"])
            assert margin==Fraction(*r["exact_room"]) and margin>Fraction(1,100)
            print(f"{i:02}: checked both physical half-intervals",flush=True)

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--archive",type=Path,required=True)
    cli.add_argument("--rows",type=Path,required=True)
    cli.add_argument("--packet",type=Path,required=True)
    cli.add_argument("--collect",type=Path)
    cli.add_argument("sources",type=int,nargs="*")
    args=cli.parse_args()
    if args.collect:
        record_packet(args.collect,args.archive,args.rows,args.packet)
    else:verify(args.packet,args.archive,args.rows,args.sources or range(46))
