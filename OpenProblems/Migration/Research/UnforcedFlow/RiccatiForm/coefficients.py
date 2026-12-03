"""Exact whole-rectangle Fourier coefficient bounds for ideal Riccati witnesses."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import numpy as np
from flint import fmpz


def read(path):
    return json.loads(path.read_bytes())


def field(re, im, order, denominator, p, q, F):
    """Fixed point enclosure of an angle derivative or a witness derivative.

    A time cosine of degree j>0 contributes half to each temporal Fourier sign.
    The reflected spatial modes use complex conjugation.
    """
    terms = {}
    total = remainder = 0
    divisor = 2*denominator*p**order
    for j in range(re.shape[0]):
        for k in range(re.shape[1]):
            r, v = int(re[j,k]), int(im[j,k])
            if not (r or v):
                continue
            if k == 0:
                assert v == 0
            for _ in range(order):
                r,v = -v,r
            mul = (k*q)**order*(1 if j else 2)*F
            r, v = r*mul, v*mul
            R, V = (2*r+divisor)//(2*divisor), (2*v+divisor)//(2*divisor)
            copies = (2 if j else 1)*(2 if k else 1)
            total += copies*(abs(R)+abs(V))
            remainder += copies*(abs(r-R*divisor)+abs(v-V*divisor))
            if not (R or V):
                continue
            for t in ((-j,j) if j else (0,)):
                terms[t,k] = R,V
                if k:
                    terms[t,-k] = R,-V
    return terms,Q(total,F),Q(remainder,divisor*F)


def prod(A,B):
    a,e=A
    b,f=B
    return a*b,a*f+b*e+e*f


def add(*terms):
    return tuple(sum(z[k] for z in terms) for k in (0,1))


def scale(A,t):
    return abs(t)*A[0],abs(t)*A[1]


def propagated(bounds):
    v,w,j,c,b,a,dc,db,da=bounds
    v2=prod(v,v)
    return [
        add((Q(39,40),0),scale(prod(w,w),3),scale(prod(v,j),Q(7,2)),scale(prod(v2,v2),Q(5,4)),dc,prod(b,b)),
        add((Q(1,40),0),scale(v2,Q(5,2)),da,scale(b,2),prod(a,a)),
        add(db,c,prod(b,a))]


class CyclicDigits:
    """Carry-free packing of a finite two-dimensional Laurent polynomial.

    Substitute X=B,Y=B^stride in Z/(B^N-1). The support condition makes
    (j,k) -> j*stride+k modulo N injective on every output coefficient.
    """
    def __init__(self,spatial,temporal,limit):
        self.stride=2*spatial+1
        self.N=self.stride*(2*temporal+1)
        self.bytes=(int(limit).bit_length()+9)//8
        self.bits=self.bytes*8
        self.offset=1<<(self.bits-1)
        assert limit+1<self.offset
        self.mod=(fmpz(1)<<(self.N*self.bits))-1
        self.bias=(self.mod//((1<<self.bits)-1))*self.offset

    def pack(self,terms,part):
        buf=bytearray(self.offset.to_bytes(self.bytes,'little')*self.N)
        for (j,k),z in terms.items():
            val=self.offset+z[part]
            assert 0<=val<2*self.offset
            at=((j*self.stride+k)%self.N)*self.bytes
            buf[at:at+self.bytes]=val.to_bytes(self.bytes,'little')
        return (fmpz(int.from_bytes(buf,'little'))-self.bias)%self.mod

    def mul(self,x,y):
        z=x*y
        z=(z & self.mod)+(z>>(self.N*self.bits))
        return z-self.mod if z>=self.mod else z

    def complex_mul(self,u,v):
        x,y=u
        z,w=v
        a=self.mul(x,z)
        b=self.mul(y,w)
        c=self.mul((x+y)%self.mod,(z+w)%self.mod)
        return (a-b)%self.mod,(c-a-b)%self.mod

    def norm(self,z):
        raw=int((z+self.bias)%self.mod).to_bytes(self.N*self.bytes,'little')
        view=memoryview(raw)
        return sum(abs(int.from_bytes(view[i:i+self.bytes],'little')-self.offset)
                   for i in range(0,len(view),self.bytes))


def check(base,index,precision,angles,meta,plan):
    F=1<<precision
    spec=plan['rows'][index]
    p,q=spec['root_num'],spec['root_den']
    ar,ai=angles['r'+str(index)],angles['i'+str(index)]
    path=base/'riccati_path_witnesses'/('s%03d.npz'%index)
    with np.load(path) as f:
        wr,wi=f['R'],f['I']
    fields=[field(ar,ai,k,meta['spatial_scale'],p,q,F) for k in (1,2,3)]
    fields.extend(field(wr[:,k],wi[:,k],d,spec['witness_den'],p,q,F)
                  for d in (0,1) for k in range(3))
    bounds=propagated([(n,e) for _,n,e in fields])
    maxes=[tuple(max(abs(key[i]) for key in z) if z else 0 for i in (0,1))
           for z,_,_ in fields]
    time,space=[max(4*max(t[i] for t in maxes[:3]),2*max(t[i] for t in maxes[3:]))
                for i in (0,1)]
    D=40*F**4
    limit=max(m[0]*D for m in bounds)
    ring=CyclicDigits(space,time,limit)
    packed=[tuple(ring.pack(t,l) for l in (0,1)) for t,_,_ in fields]
    v,w,j,c,b,a,dc,db,da=packed
    zero=(fmpz(1),fmpz(0))
    mult=ring.complex_mul
    def defect(components):
        return sum(ring.norm(sum(z[k]*m for z,m in components)%ring.mod) for k in (0,1))
    v2=mult(v,v)
    s0=defect([(zero,39*F**4),(mult(w,w),120*F**2),(mult(v,j),140*F**2),
        (mult(v2,v2),50),(dc,40*F**3),(mult(b,b),-40*F**2)])
    s1=defect([(zero,-F**4),(v2,-100*F**2),(da,40*F**3),(b,80*F**3),(mult(a,a),-40*F**2)])
    s2=defect([(db,40*F**3),(c,40*F**3),(mult(b,a),-40*F**2)])
    out=[Q(n,D)+pair[1] for n,pair in zip([s0,s1,s2],bounds)]
    upper=max(out[:2])+out[2]
    ceiling=lambda x:-((-x.numerator)//x.denominator)
    return dict(index=index,bits=precision,root=[p,q],spatial_degree=space,time_degree=time,
        packed_bytes=ring.bytes,witness_sha256=sha256(path.read_bytes()).hexdigest(),
        coefficient_sums=[s0,s1,s2],common_denominator=D,
        rounding_errors=[[z[1].numerator,z[1].denominator] for z in bounds],
        error_upper_trillionths=ceiling(upper*10**12))


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--inputs',type=Path,required=True)
    cli.add_argument('--output',type=Path,required=True)
    cli.add_argument('--start',type=int,required=True)
    cli.add_argument('--stop',type=int,required=True)
    cli.add_argument('--precision',type=int,default=42)
    args=cli.parse_args()
    A=np.load(args.inputs/'cheb_adapt.npz')
    meta=read(args.inputs/'cheb_adapt.json')
    plan=read(args.inputs/'riccati_path.json')
    out=read(args.output) if args.output.exists() else []
    assert [r['index'] for r in out]==list(range(args.start,args.start+len(out)))
    assert all(r['bits']==args.precision for r in out)
    for i in range(args.start+len(out),args.stop):
        info=check(args.inputs,i,args.precision,A,meta,plan)
        out.append(info)
        tmp=args.output.with_suffix('.tmp')
        tmp.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
        tmp.replace(args.output)
        print(i,info['error_upper_trillionths'],info['time_degree'],info['spatial_degree'],flush=True)
