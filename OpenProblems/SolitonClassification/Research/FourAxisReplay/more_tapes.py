"""Feasibility and exact scalar comparisons for the four longer closing shots."""
import argparse,json,math,sys
from fractions import Fraction as Q
from pathlib import Path
from layout import here,profiles,m

def coefficients(z):
    cs=[[v] for v in z];k,v,p,q,b,t=cs;square=[]
    for n in range(m.N):
        sq=m.conv(k,k,n);square.append(sq)
        kp,kq=m.conv(k,p,n),m.conv(k,q,n)
        f=[(8*v[n][0],8*v[n][1]),m.neg(m.add(m.divn(m.conv(square,k,n),16),m.add(m.divn(p[n],8),m.divn(m.conv(b,q,n),8)))),
           m.neg(kq),m.add(m.ONE if n==0 else m.ZERO,kp),m.ZERO,k[n]]
        for col,x in zip(cs,f):col.append(m.divn(x,n+1))
    return cs,square

def evals(table,time,pad):
    values=[]
    for column in table:
        acc=m.ZERO
        for coef in reversed(column):
            acc=m.add(coef,m.mul(time,acc))
        values.append((acc[0],acc[1]+pad))
    return values

def polcolumn(z,state,sq):
    W=[[v] for v in z];K,V,P,Qv,B,H=W;k,v,p,q,b,t=state
    for n in range(m.N):
        c,w=m.conv(sq,K,n)
        rhs=[(8*V[n][0],8*V[n][1]),m.add(m.neg(m.divn((3*c,3*w),16)),m.add(m.neg(m.divn(P[n],8)),m.add(m.neg(m.divn(m.conv(b,Qv,n),8)),m.neg(m.divn(m.conv(q,B,n),8))))),
             m.add(m.neg(m.conv(k,Qv,n)),m.neg(m.conv(q,K,n))),m.add(m.conv(k,P,n),m.conv(p,K,n)),m.ZERO,K[n]]
        for col,x in zip(W,rhs):col.append(m.divn(x,n+1))
    return W

def shot(profile,exp,broad):
    m.N=20 if broad else 26
    m.PAD=10**9 if broad else 10**3
    d,k,T=map(Q,profile['parameters']);r=Q(1,2**exp) if broad else Q(0)
    end=T+r;N=math.ceil(end*134);h=end/N
    start=[m.ofq(k),m.ZERO,m.ofq(-d),m.ZERO,m.ZERO,m.ZERO]
    rr=math.ceil(r*m.M)
    for i in [0,2]:
        a,b=start[i];start[i]=(a,b+rr)
    ws=[[m.ZERO]*6 for _ in range(2)]
    ws[0][2]=(-m.M,0);ws[1][0]=(m.M,0)
    z=start
    steps=[];wslist=[]
    for n in range(N):
        assert all(abs(c)+b<=(m.M//100 if i==4 else 3*m.M) for i,(c,b) in enumerate(z[:5]))
        cs,sq=coefficients(z)
        if broad:
            assert all(max(abs(c)+b for c,b in col)<=250*m.M for col in ws)
        if n==N-1 and broad:
            tm=list(m.ofq(h-r))
            tm[1]+=rr
        else:
            tm=m.ofq(h)
        if broad:
            wsnext=[evals(polcolumn(w,cs,sq),tm,10**12) for w in ws]
            wslist.append(ws)
            ws=wsnext
        steps.append(z)
        z=evals(cs,tm,m.PAD)
    return N,z,ws,steps,wslist

def bounds(x):return (Q(x[0]-x[1],m.M),Q(x[0]+x[1],m.M))
def tiny(x):return float(x[0]/m.M),float(x[1]/m.M)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('index',type=int);p.add_argument('--exp',type=int,required=True);p.add_argument('--dump',action='store_true')
    a=p.parse_args()
    profile=json.loads((profiles/('profile%d.json'%a.index)).read_bytes())
    results={}
    for b in [False,True]:
        N,z,ws,steps,w=shot(profile,a.exp,b)
        results['wide' if b else 'center']=dict(N=N,end=z,variation=ws if b else [])
        if a.dump:
            (here/f'profile{a.index}_{a.exp}_{int(b)}.json').write_text(json.dumps(dict(steps=steps,last=z,columns=w,colend=ws),separators=(',',':')))
        print(a.index,a.exp,b,N,[tiny(x) for x in z], [[tiny(col[i]) for i in [1,3,5]] for col in ws] if b else '',flush=True)
    (here/f'profile{a.index}_{a.exp}_end.json').write_text(json.dumps(results))

