"""Validated reflected arclength shooting for homothetic elastic expanders."""
import argparse
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Run without -O so all interval assertions are active.')
try:
    from flint import arb, arb_mat, arb_poly, ctx
except ImportError:
    sys.path.insert(0, str(here.parents[1] / 'pydeps'))
    from flint import arb, arb_mat, arb_poly, ctx


profiles = [
    (1, ['0.38115134452992677','0.4758951071838589','5.678811926179485']),
    (-1, ['1.6742848235233003','1.993803785930267','6.498190601749599']),
    (2, ['1.1202356876920174','1.3504867971136052','8.22362224888693']),
    (-2,['1.699753926571124','2.0225831990076477','9.012006798306977']),
    ((1,6),['2.721011746495837','2.3996269478895877','2.5176639590121384']),
]


def field(z):
    k,v,p,q,t = z[:5]
    rhs = [v,-k**3/2-p,-k*q,1+k*p,k]
    for j in range(5,len(z),5):
        K,V,P,Q,_ = z[j:j+5]
        rhs.extend([V,-3*k*k*K/2-P,-K*q-k*Q,K*p+k*P,K])
    return rhs


def tube(z,h):
    first=list(map(lambda f: (h*abs(f)).upper(), field(z)))
    widths=[2*s+arb(1)/1000 for s in first]
    for _ in range(18):
        B=[s+arb(0,r) for s,r in zip(z,widths)]
        needed=[(h*abs(f)).upper() for f in field(B)]
        if all(a<b for a,b in zip(needed,widths)):
            return B
        widths=[max(a, (2*b+h/1024).upper()) for a,b in zip(widths,needed)]
    raise ValueError('Picard enclosure failed')


def jet(z, order):
    polys=[arb_poly([s]) for s in z]
    k,v,p,q,t=polys[:5]
    for i in range(order):
        k2=k*k
        rows=[v[i],-(k2*k)[i]/2-p[i],-(k*q)[i],int(i==0)+(k*p)[i],k[i]]
        for j in range(5,len(z),5):
            K,V,P,Q,_=polys[j:j+5]
            rows.extend([V[i],-3*(k2*K)[i]/2-P[i],-(K*q)[i]-(k*Q)[i],(K*p)[i]+(k*P)[i],K[i]])
        for poly,c in zip(polys,rows):poly[i+1]=c/(i+1)
    return polys


def evolve(initial,r,steps,order,geometry=False):
    d,k,ell=[arb(x)+arb(0,r) for x in initial]
    z=list(map(arb,[k,0,-d,0,0]))
    if geometry:z+=list(map(arb,[0,0,-1,0,0,1,0,0,0,0]))
    h=ell/steps
    signs=[];boxes=[];nodes=[]
    for i in range(steps):
        B=tube(z,h.upper())
        if geometry:
            kb,vb=B[:2]
            signs.append(('+' if kb>0 else '-' if kb<0 else '0', '+' if vb>0 else '-' if vb<0 else '0'))
            boxes.append(B[:5]);nodes.append(z[:5])
        low=jet(z,order-1); rem=jet(B,order)
        z=[poly(h)+h**order*tail[order] for poly,tail in zip(low,rem)]
        assert all(u.is_finite() for u in z)
    nodes.append(z[:5])
    return z,signs,boxes,nodes


def exactbounds(x):
    def ep(a):
        c,e=a.man_exp();return [str(c),int(e)]
    return [ep(x.lower()),ep(x.upper())]


def certify(idx,steps=256,order=16):
    n,initial=profiles[idx]; radius=arb(1)/2**40
    center,_,_,_=evolve(initial,arb(0),steps,order)
    z,signs,boxes,nodes=evolve(initial,radius,steps,order,True)
    angle=arb.pi()*n if isinstance(n,int) else arb.pi()*n[0]/n[1]
    inds=(1,3,4);F=arb_mat([[center[1]],[center[3]],[center[4]-angle]])
    f=field(z[:5]);J=arb_mat([[z[j+5],z[j+10],f[j]] for j in inds])
    C=arb_mat([[J[i,j].mid() for j in range(3)] for i in range(3)]).inv()
    C=arb_mat([[C[i,j].mid() for j in range(3)] for i in range(3)])
    assert C.det()!=0 and abs(C.det())>0
    D=arb_mat([[int(i==j) for j in range(3)] for i in range(3)])-C*J
    q=max(sum(abs(D[i,j]).upper() for j in range(3)).upper() for i in range(3))
    shift=max(abs(w[0]).upper() for w in (C*F).tolist())
    print('normalized shift, row norm',float(shift/radius),float(q),flush=True)
    assert shift/radius+q<1
    # Every ambiguous tube is within one connected block; strict transversality
    # there and opposite endpoint signs give one simple zero on the half-arc.
    left=next(i for i,s in enumerate(signs) if s[0]=='0')
    right=max(i for i,s in enumerate(signs) if s[0]=='0')
    assert all(s[0]=='+' for s in signs[:left]);assert all(s[0]=='-' for s in signs[right+1:])
    assert all(s[1]=='-' for s in signs[left:right+1]);assert 0<left<=right<steps-1
    assert all(all(abs(b)<arb(c)/2 for b,c in zip(B[:4],[17,9,17,17])) for B in boxes)
    rec=dict(turn=n,parameters=initial,radius='2^-40',precision=ctx.prec,steps=steps,order=order,zero_steps=[left,right],
             residual_at_center=[exactbounds(F[i,0]) for i in range(3)],row_norm=exactbounds(q),normalized_shift=exactbounds(shift/radius))
    if idx in (0,2):
        assert -z[0]>arb(9)/4;rec['curvature']='terminal |k| > 9/4'
    if idx in (1,3):
        assert all(abs(B[0])<arb(21)/10 for B in boxes);rec['curvature']='global |k| < 21/10'
    if idx==4:
        sn,cs=angle.sin(),angle.cos()
        for i,B in enumerate(boxes):
            k,v,p,q,th=B;S,C=th.sin(),th.cos();X,Y=-q*S-p*C,q*C-p*S
            assert S+C>arb(2)/5
            if i<steps//8:assert C>arb(1)/2
            else:assert Y>0
            if i>=7*steps//8:assert -sn*S-cs*C < -arb(1)/2
            else:assert sn*X-cs*Y>0
        assert z[2]<0;rec['wedge']='positive seams on interior, d(y-x)/ds > 2/5'
    (here/f'profile{idx}.json').write_text(json.dumps(rec,indent=2)+'\n')
    return boxes,nodes,rec


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('idx',type=int);parser.add_argument('--steps',type=int,default=256);parser.add_argument('--order',type=int,default=16)
    args=parser.parse_args();ctx.prec=192;certify(args.idx,args.steps,args.order)
