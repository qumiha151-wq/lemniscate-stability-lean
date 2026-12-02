from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import json
from layout import here,profiles
D=10**28
def ball(pair):
    c,r=pair
    return Q(c-r,D),Q(c+r,D)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def mult(x,y):
    a=[s*t for s,t in product(x,y)]
    return min(a),max(a)
def scale(x,v):return mult(x,(Q(v),Q(v)))
def divinv(A):
    a=[[Q(v) for v in row]+[Q(i==j) for j in range(3)] for i,row in enumerate(A)]
    for col in range(3):
        k=next(i for i in range(col,3) if a[i][col])
        a[col],a[k]=a[k],a[col]
        pivot=a[col][col];a[col]=[q/pivot for q in a[col]]
        for j in range(3):
            if j!=col:a[j]=[u-a[j][col]*v for u,v in zip(a[j],a[col])]
    return [r[3:] for r in a]
def up(q,n=10**8):return Q(-(-q.numerator*n//q.denominator),n)
def mid(x,n=100000):return Q(round(n*(x[0]+x[1])/2),n)
def run(i,ex):
    raw=json.loads((here/f'profile{i}_{ex}_end.json').read_bytes())
    b=raw['wide'];a=raw['center']
    k,p=ball(b['end'][0]),ball(b['end'][2])
    time=[add(scale(mult(mult(k,k),k),Q(-1,2)),neg(p)),add((1,1),mult(k,p)),k]
    cols=[[scale(ball(c[1]),8),ball(c[3]),ball(c[5])] for c in b['variation']]+[time]
    A=list(map(list,zip(*cols)))
    R=[[mid(c) for c in row] for row in A]
    B=[[Q(round(x*100000),100000) for x in row] for row in divinv(R)]
    eta=max(max(abs(lo-c),abs(hi-c)) for row,rr in zip(A,R) for (lo,hi),c in zip(row,rr))
    M=3*max(abs(c) for row in B for c in row)
    defect=3*max(abs((s==t)-sum(B[s][j]*R[j][t] for j in range(3))) for s in range(3) for t in range(3))
    pi=(Q('3.14159265358979323846'),Q('3.14159265358979323847'))
    turn=[1,-1,2,-2][i]
    resid=max(max(abs(z) for z in r) for r in [scale(ball(a['end'][1]),8),ball(a['end'][3]),add(ball(a['end'][5]),scale(pi,-turn))])
    q=defect+3*M*eta
    total=q+M*resid*2**ex
    assert total<1,(i,float(total))
    result=dict(profile=i,box_radius=f'1/{2**ex}',N=a['N'],matrix=[[str(x) for x in row] for row in R],
        inverse=[[str(x) for x in row] for row in B],max_matrix_entry_error=str(up(eta)),
        preconditioner_norm=str(up(M)),preconditioner_defect=str(up(defect)),contraction=str(up(q)),
        normalized_total=str(up(total)),center_residual=str(up(resid,10**18)))
    print(i,float(q),float(total),flush=True)
    return result
if __name__=='__main__':
    (here/'four_root_bounds.json').write_text(json.dumps([run(i,k) for i,k in enumerate([30,32,35,36])],indent=2))

