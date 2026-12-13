"""Whole-panel verification by dyadic polynomial residuals.
Floating point only proposes the degrees and the trial direction.
Every inequality is recomputed with integers and fractions.
"""
import argparse, json, math, os, sys, time
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import numpy as np
from local_angles import panels, compress, PAIR_HASH
from local_algebra import (mirror, l1, conv, derivatives, forces, trace_product,
                           add, product, cheb_norm, cubic)
from scalar_cubics import rows

BITS, WBITS, GBITS = 68, 62, 66
Q,Fw,G = 1<<BITS, 1<<WBITS, 1<<GBITS


def propose(X,h,tight):
    """Heuristic only. Choosing an insufficient support makes a test fail."""
    a = np.array([[(abs(x)+abs(y))>>944 for x,y in z] for z in X],float)/2.**130
    a[:,1:] *= 2
    k = np.arange(a.shape[1],dtype=float)
    A,B = np.sum(k*a),np.sum(k*k*a)
    weight = float(h)*(k*(B+28*A**3)+k*k*(A+28*B)) + 0.2
    e = a*weight
    def choose(v):
        return max(1,len(v)-int(np.searchsorted(np.cumsum(v[::-1]),1.0e-8/10**tight))-1)
    return choose(e.sum(1)), choose(e.sum(0))


def direction(q,tight):
    """Construct a trial series for exp(i*q) by its time differential law."""
    n = len(q[0])//2
    M = 1 << (max(64,8*n)-1).bit_length()
    z = np.array(q,dtype=float)
    z = (z[:,:,0]+1j*z[:,:,1])/float(Q)
    qx = np.fft.irfft(z[:,n:],n=M,norm='forward')
    w = [np.exp(1j*qx[0])]
    for j in range(1,len(q)+8):
        w.append((1j/j)*sum(l*qx[l]*w[j-l] for l in range(1,min(j+1,len(q)))))
    c = np.fft.fft(np.array(w),axis=1,norm='forward')
    k = np.arange(M//2)
    cap = (abs(c[:,:M//2])+abs(c[:,-k]))*(1+k+np.sum(abs(z)*abs(np.arange(-n,n+1))))
    def choose(v):
        return max(1,len(v)-int(np.searchsorted(np.cumsum(v[::-1]),1.e-9/10**tight))-1)
    r = choose(cap.sum(1))
    m = min(choose(cap.sum(0)), max(2*n,64))
    # No truncation or rounding is trusted. Integers alone enter the tests.
    return [[(round(float(a.real)*Fw),round(float(a.imag)*Fw))
             for a in row[np.arange(-m,m+1)]] for row in c[:r+1]]


def tangent(q,v,W):
    """Verify the spatial residual, trace at x=0 and one scalar Taylor bound."""
    m = len(W[0])//2
    n = len(v[0])//2
    d = conv(v,W)
    err = 0
    for j,t in enumerate(d):
        for k,(a,b) in enumerate(t,-n-m):
            if j<len(W) and abs(k)<=m:
                x,y = W[j][k+m]
                a -= k*Q*x
                b -= k*Q*y
            err += abs(a)+abs(b)
    ex = F(err,Q*Fw)
    # At x=0 both Fourier traces are ordinary polynomials in y.
    q0 = [sum(x for x,y in t) for t in q]
    assert all(sum(y for x,y in t)==0 for t in q)
    x0 = [sum(x for x,y in t) for t in W]
    y0 = [sum(y for x,y in t) for t in W]
    def diff(u):
        return [k*v for k,v in enumerate(u) if k]
    p = [x*Q for x in diff(x0)]
    r = [y*Q for y in diff(y0)]
    a = add(p,product(diff(q0),y0))
    b = add(r,product(diff(q0),[-x for x in x0]))
    ey = F(sum(map(abs,a))+sum(map(abs,b)),Q*Fw)
    z = F(q0[0],Q)
    assert abs(z)<=4
    re,im = F(1),F(0)
    for j in range(31,0,-1):
        re,im = 1-im*z/j,re*z/j
    e0 = abs(re-F(x0[0],Fw))+abs(im-F(y0[0],Fw))+F(1,10**15)
    return e0,ey,ex


def verify(q,errors,h,W,curves):
    v,w = derivatives(q)
    A,B = F(l1(v),Q),F(l1(w),Q)
    d0,d1,d2 = errors
    eH = h*(d2*(2*B+d2)+2*d1*(A+d1)**3)
    eP = h*(d1*(B+d2)+A*d2)
    L,U,roundU = forces(v,w,h,Q,G)
    M = F(2*l1(U),G)
    e0,ey,ex = tangent(q,v,W)
    eR = 14*eH+eP+roundU+M*(e0+ey+7*ex+d0)
    C = trace_product(U,W,G,Fw)
    _,de = cubic(curves[0])
    b,db = cubic(curves[1])
    ef = cheb_norm(add(L,de))[0]
    drift = add(product(L,b),[-x for x in add(C,db)])
    df = cheb_norm(drift)[1]
    bmax = cheb_norm(b)[0]
    # Angle f includes pi, hence the minus sign on C.
    return [ef,eH,df,bmax,eR,ef+eH,df+bmax*eH+eR,M,ex,ey,e0,eP,roundU,d0,d1,d2]


def run(X,h,curves,tight=0):
    r,n = propose(X,h,tight)
    q,errors = compress(X,r,n,BITS)
    q = mirror(q)
    W = direction(q,tight)
    ans = verify(q,errors,h,W,curves)
    return [r,n,len(W)-1,len(W[0])//2],ans

# All recorded bounds round upward, including signed drift.
UNIT = 10**16
COLUMNS = ['log_polynomial','stress_error','drift_polynomial','barrier_size',
           'velocity_error','log_total','drift_total','transport_size','space_residual',
           'trace_residual','origin_error','product_error','rounding_error',
           'angle_tail','slope_tail','second_tail']
LIMITS = {0:F(1,100000), 1:F(1,10**8), 2:-F(4,10**7), 3:1, 7:1, 8:F(1,10**8),
          9:F(1,10**8), 10:F(1,10**8), 11:F(1,10**8), 12:F(1,10**8), 13:F(1,10**8)}


def worker(job):
    i,h,X,curves = job
    for tight in (0,1,2):
        sizes,ans = run(X,h,curves,tight)
        nums = [math.ceil(v*UNIT) for v in ans]
        if all(nums[j]<=c*UNIT for j,c in LIMITS.items()):
            assert ans[5]<=F(1,50000) and ans[6]<=0
            return [i,tight,*sizes,*nums]
    raise ArithmeticError((i,sizes,[(COLUMNS[j],nums[j]) for j,c in LIMITS.items() if nums[j]>c*UNIT]))


def check(archive,project,threads):
    from concurrent.futures import ProcessPoolExecutor
    from collections import deque
    curves = rows(archive)
    pending = deque()
    out = []
    start = time.monotonic()
    with ProcessPoolExecutor(max_workers=threads) as pool:
        def get():
            row = pending.popleft().result()
            assert row[0]==len(out)
            out.append(row)
            if len(out)%20==0:
                print(len(out), 'panels in',round(time.monotonic()-start,2),'seconds',flush=True)
        for i,h,X in panels(archive,project):
            pending.append(pool.submit(worker,(i,h,X,curves[i])))
            if len(pending) >= 2*threads:
                get()
        while pending:
            get()
    assert len(out)==454
    maxima = {name:max((t[j+6],t[0]) for t in out) for j,name in enumerate(COLUMNS)}
    return dict(paired_hash_stream_sha256=PAIR_HASH,columns=['forward','tightening',
        'angle_degree','angle_order','direction_degree','direction_order']+COLUMNS,
        denominator_from_column_6=UNIT,bit_counts=[BITS,WBITS,GBITS],
        limits={COLUMNS[j]:int(c*UNIT) for j,c in LIMITS.items()},maxima_and_forward_index=maxima,
        rows=out)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--archive',required=True,type=Path)
    ap.add_argument('--project',required=True,type=Path)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--output',required=True,type=Path)
    a = ap.parse_args()
    result = check(a.archive,a.project,a.jobs)
    a.output.write_bytes((json.dumps(result,sort_keys=True,separators=(',',':'))+'\n').encode())
    print(result['maxima_and_forward_index'])


if __name__ == '__main__':
    main()
