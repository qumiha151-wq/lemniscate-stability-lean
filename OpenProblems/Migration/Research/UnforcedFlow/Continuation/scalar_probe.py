"""Optional floating-point diagnostic of the two local inequalities.
This is a finite sample, not an interval certificate. Requires numpy.
"""
import argparse
from pathlib import Path
import json
import numpy as np
from numpy.polynomial import chebyshev as ch
from scalar_cubics import rows, D


def full(A, j):
    l, r, t = [A[k+str(j)] for k in ('left','right','tail')]
    return np.concatenate([[(l+r)/2-t[::2].sum(0),(r-l)/2-t[1::2].sum(0)],t])


def bernstein(ctrl, x):
    a,b,c,d = np.array(ctrl)/D
    y = 1-x
    value = a*y**3+3*b*x*y**2+3*c*x*x*y+d*x**3
    slope = 3*(b-a)*y*y+6*(c-b)*x*y+3*(d-c)*x*x
    return value, slope


def sample(A, B, j, x, h, pair):
    q = full(B,j)
    m = full(A,j)
    q[:len(m),:m.shape[1]] += m
    fq = ch.chebval(2*x-1,q).T
    M = fq.shape[1]
    N = 2**int(np.ceil(np.log2(8*M)))
    k = np.arange(M)*1j
    def rfft(f):
        return np.fft.irfft(f,n=N,norm='forward',axis=-1)
    theta = rfft(fq)
    v = rfft(k*fq)
    w = rfft(k**2*fq)
    H = w*w-v**4/2
    L = H.mean(1)*h
    ft = np.fft.rfft(H,axis=-1,norm='forward')
    ft[:,0] = 0
    ft[:,1:] /= 1j*np.arange(1,ft.shape[-1])
    U = rfft(ft)-v*w
    R = -h*np.mean(U*np.sin(theta),axis=-1)
    e, de = bernstein(pair[0],x)
    b, db = bernstein(pair[1],x)
    return [max(abs(L+de)),max(R+L*b-db),max(abs(v).max(1))]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",required=True,type=Path)
    p.add_argument("--nodes",default=15,type=int)
    args = p.parse_args()
    path = args.archive
    table = rows(path)
    meta = json.loads((path/'radau_tight.json').read_bytes())['rows']
    x = np.linspace(0,1,args.nodes)
    allvalues = []
    for i in range(227):
        name = 's%03d.npz' % i
        with np.load(path/'radau_tight_slabs'/name) as A, np.load(path/'correct_early_slabs'/name) as B:
            for j in (0,1):
                r = sample(A,B,j,x,meta[i]['sub'][j]['h'],table[2*i+j])
                allvalues.append(r)
    t = np.array(allvalues)
    print("Sample only; no continuous bounds.")
    print("nodes per interval",args.nodes,"intervals",len(t))
    for col,name in enumerate(["log error","upper barrier error","absolute angle slope"]):
        print(name,t[:,col].max(),"at half-slab",t[:,col].argmax())


if __name__ == "__main__":
    main()
