"""Construct and independently replay a scalar nonnegative-square Fourier witness."""
import argparse
from fractions import Fraction
from functools import reduce
import hashlib
import json
from math import gcd,lcm
from pathlib import Path
import re
import sys
import numpy as np

here=Path(__file__).resolve().parent
source=here.parent/"migration_riccati_form"
archive=source/"restored"
sys.path.insert(0,str(source))
from packed_spatial import exact_residual

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):return json.loads(path.read_bytes())

def envelopes():
    rows=[[int(x) for x in re.findall(r"\d+",s)] for s in (source/"RiccatiCertifiedRows.lean").read_text("utf8").splitlines() if s.startswith("  ⟨")]
    assert len(rows)==454
    D=2**48
    return [Fraction(29*(k+dk)**4+8*(w+dw)**2*D**2,16*D**4) for k,w,dk,dw,_ in rows]

def candidate(i,z,c,E,T=6,K=2048):
    M=128
    N=1<<(8*(z.shape[1]-1)).bit_length()
    space=np.arange(z.shape[1]);time=np.arange(z.shape[0])
    vals=np.empty((M,N))
    for j in range(M):
        spec=np.cos(2*np.pi*j/M*time)@z
        v=np.fft.irfft(1j*c*space*spec,n=N)*N
        w=np.fft.irfft(-(c*space)**2*spec,n=N)*N
        vals[j]=29/16*v**4+w**2/2
    peak=vals.max()
    B=Fraction(round(float((E+peak)/2)*2**20),2**20)
    assert peak<B<E
    half=np.fft.rfft2(np.sqrt(float(B)-vals))/(M*N)
    z0=(half[:T+1,:K+1]+half[np.mod(-np.arange(T+1),M),:K+1])/2
    R=np.rint(z0.real*2**34).astype(np.int64)
    I=np.rint(z0.imag*2**34).astype(np.int64);I[:,0]=0
    check=np.zeros_like(half);check[:T+1,:K+1]=(R+1j*I)/2**34
    check[-T:,:K+1]=check[1:T+1,:K+1][::-1]
    field=np.fft.irfft2(check,s=(M,N),axes=(0,1))*(M*N)
    coeff=np.fft.rfft2(vals+field**2-float(B))/(M*N)
    mag=abs(coeff.real)+abs(coeff.imag)
    rough=2*mag.sum()-mag[:,0].sum()-mag[:,-1].sum()
    return B,R,I,float(rough)

def integer_slices(R,I,order,q):
    result=[]
    for j in range(len(R)):
        data={}
        for k in np.flatnonzero((R[j]!=0)|(I[j]!=0)):
            k=int(k);r,s=int(R[j,k]),int(I[j,k])
            if order==1:r,s=-s,r
            if order==2:r,s=-r,-s
            fac=(q*k)**order*(2 if j==0 and order else 1)
            a,b=fac*r,fac*s
            if not a and not b:continue
            data[k]=(a,b)
            if k:data[-k]=(a,-b)
            else:assert b==0
        result.append(data)
    return result

def replay(R,I,p,q,den,B,Hr,Hi):
    v=integer_slices(R,I,1,q);w=integer_slices(R,I,2,q);h=integer_slices(Hr,Hi,0,1)
    D0=16*(2*den*p)**4;D1=2*(2*den*p*p)**2;DH=(2**34)**2
    D=lcm(D0,D1,DH,B.denominator)
    parts=exact_residual(v,w,h,max(R.shape[1]-1,Hr.shape[1]-1),D0,D1,DH,D,B)
    return Fraction(sum(parts),D),parts

def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("sources",nargs="+",type=int)
    cli.add_argument("--exact",action="store_true");args=cli.parse_args()
    manifest=archive/"frozen_manifest.json";assert sha(manifest)=="1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773"
    pins={o["path"]:o["sha256"] for o in load(manifest)["files"]}
    for name in ("cheb_adapt.npz","cheb_adapt.json","riccati_path.json"):assert sha(archive/name)==pins[name]
    den=load(archive/"cheb_adapt.json")["spatial_scale"];plan=load(archive/"riccati_path.json")["rows"];caps=envelopes()
    out=here/"candidates";out.mkdir(exist_ok=True)
    with np.load(archive/"cheb_adapt.npz") as f:
        for i in args.sources:
            assert 0<=i<46
            R,I=f[f"r{i}"],f[f"i{i}"];E=min(caps[2*i:2*i+2]);c=Fraction(plan[i]["root_den"],plan[i]["root_num"])
            field=(R.astype(float)+1j*I.astype(float))/den
            for t,k in ((6,2048),(8,3072),(10,4096)):
                B,Hr,Hi,rough=candidate(i,field,float(c),float(E),t,k)
                if float(E-B)-rough>0.02:break
            else:raise ArithmeticError(f"Insufficient proposed reserve on source {i}")
            witness=out/f"w{i:03}.npz";np.savez_compressed(witness,R=Hr,I=Hi)
            rec=dict(source=i,angle_denominator=den,clock=[c.numerator,c.denominator],witness_denominator=2**34,
                witness_sha256=sha(witness),B=[B.numerator,B.denominator],envelope=[E.numerator,E.denominator],estimated_mass=rough)
            print(i,'estimated room',round(float(E-B)-rough,6),flush=True)
            if args.exact:
                mass,parts=replay(R,I,c.denominator,c.numerator,den,B,Hr,Hi)
                exact=E-B-mass
                print(i,'exact room',float(exact),flush=True)
                assert exact>Fraction(1,100)
                rec.update(exact_mass=[mass.numerator,mass.denominator],integer_component_sums=parts,
                    exact_room=[exact.numerator,exact.denominator])
            target=out/f"{'exact' if args.exact else 'proposal'}{i:03}.json"
            target.write_text(json.dumps(rec,indent=2)+"\n",encoding="utf8")
if __name__=="__main__":main()
