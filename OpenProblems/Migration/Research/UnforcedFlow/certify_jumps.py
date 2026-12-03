"""Exact integer bounds on every jump of the dyadic reference, including its true initial error."""
from trajectory import np,here,seedpath,argparse,json
from fractions import Fraction as Q
from math import isqrt
from hashlib import sha256
def norm(re,im,D):
    out=[0,0,0]
    for k,(aa,bb) in enumerate(zip(re,im)):
        t=int(aa)**2+int(bb)**2;s=isqrt(t);s+=(s*s!=t);s*=1 if k==0 else 2
        out[0]+=s;out[1]+=(1+k*k)*s;out[2]+=k**4*s
    return [Q(v,D) for v in out]
def capped(x,D):return (x.numerator*D+x.denominator-1)//x.denominator
def state(A,sign):
    A=A.astype(object);return np.sum(A*(np.array([sign**j for j in range(len(A))],dtype=object)[:,None]),axis=0)
def shape(a,m):
    v=np.zeros(m,dtype=object);v[:len(a)]=a;return v
def start(seed):
    D=2*seed['closure']['center_denominator'];den=seed['denominator'];f=D//(2*den);m=seed['degree']
    a=[seed['constant']*(D//den)]+[x*f for x in seed['cosine']]
    b=[0]+[-x*f for x in seed['sine']]
    for (trig,k),x in zip(seed['correction_basis'],seed['closure']['center_numerators']):
        if trig=='sin':b[k]-=x
        else:a[k]+=x
    return np.array(a,dtype=object),np.array(b,dtype=object),D
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');args=p.parse_args()
    refpath=here/(args.source+'.npz');m=json.loads((here/(args.source+'.json')).read_bytes());O=m['spatial_scale'];den=10**32
    f=np.load(refpath);seed=json.loads(seedpath.read_bytes());prev=start(seed);rows=[]
    for i in range(m['slices']):
        ar=f['r'+str(i)];bi=f['i'+str(i)];thisr=state(ar,-1);thisi=state(bi,-1);oldR,oldI,oldD=prev
        D=max(O,oldD);assert D%oldD==0 and D%O==0
        n=max(len(thisr),len(oldR));dr=shape(thisr,n)*(D//O)-shape(oldR,n)*(D//oldD);di=shape(thisi,n)*(D//O)-shape(oldI,n)*(D//oldD)
        W,X,S4=norm(dr,di,D)
        if i==0:
            radius=Q(1,seed['closure']['exact_root_box_radius_denominator']);ks=[k for _,k in seed['correction_basis']]
            W+=len(ks)*radius;X+=sum(1+k*k for k in ks)*radius;S4+=sum(k**4 for k in ks)*radius
        h=Q(m['knots'][i+1]-m['knots'][i],m['time_scale'])
        rows.append(dict(W=capped(W,den),X=capped(X,den),graph=capped(W+h*S4,den)))
        prev=state(ar,1),state(bi,1),O
    total={k:sum(q[k] for q in rows) for k in ('W','X','graph')}
    out=dict(input_sha256=sha256(refpath.read_bytes()).hexdigest(),seed_sha256=sha256(seedpath.read_bytes()).hexdigest(),rounding_denominator=den,
             initial=rows[0],total=total,rows=rows)
    (here/(args.out+'.json')).write_text(json.dumps(out,indent=2));print({k:v/den for k,v in total.items()},flush=True)

