"""Arb enclosure of the continuous-time residual of an explicit dyadic piecewise Fourier path."""
from trajectory import np,here,argparse,json
from fractions import Fraction as Q
from hashlib import sha256
from flint import arb,acb,acb_poly,arb_poly,ctx

def polys(r,i,D):
    pp=[]
    for aa,bb in zip(r,i):
        z=[acb(arb(int(x))/D,arb(int(y))/D) for x,y in zip(aa,bb)]
        pp.append(acb_poly([t.conjugate() for t in z[:0:-1]]+z))
    return pp
def shifted(g,d):
    return g.left_shift(d) if d else g
def combo(P,weights):
    out=acb_poly([])
    for p,s in zip(P,weights):out+=p*s
    return out
def bound(z,D=10**25):
    return int((z.upper()*D).ceil().unique_fmpz())
def slab(r,im,D,h,nd):
    p=r.shape[0]-1;m=r.shape[1]-1;P=polys(r,im,D)
    coeff=[t.coeffs()+[acb(0)]*(2*m+1-len(t)) for t in P]
    # Native FLINT multiplies the complete Laurent polynomials; differentiation and inverse differentiation are exact in the mode index.
    ids=list(range(-m,m+1))
    P1=[acb_poly([v*acb(0,k) for k,v in zip(ids,row)]) for row in coeff]
    P2=[acb_poly([v*(-k*k) for k,v in zip(ids,row)]) for row in coeff]
    P4=[acb_poly([v*(k**4) for k,v in zip(ids,row)]) for row in coeff]
    hreal=arb(h.numerator)/h.denominator
    nodes=[arb.legendre_p_root(5*p+1,j,True) for j in range(5*p+1)]
    inv=[acb(0,-arb(1)/k) if k else acb(0) for k in range(-4*m,4*m+1)]
    energy=arb_poly([])
    for x,wgt in nodes:
        T=[arb(1),x];dT=[arb(0),arb(1)]
        for l in range(2,p+1):
            T.append(2*x*T[-1]-T[-2]);dT.append(2*T[-2]+2*x*dT[-1]-dT[-2])
        v=combo(P1,T);w=combo(P2,T);v2=v*v;raw=shifted(w*w,2*m)-(v2*v2)*arb('0.5')
        mix=acb_poly([a*b for a,b in zip(raw.coeffs(),inv)])
        left=combo(P4,T)+combo(P,dT)*(2/hreal)
        res=shifted(left,4*m)+shifted(v2*w,2*m)*arb('2.5')-v*mix
        sq=arb_poly([q.real*q.real+q.imag*q.imag for q in res.coeffs()])
        energy+=sq*(wgt/2)
    z=[arb(max(arb(0),x.upper())).sqrt() for x in energy.coeffs()]
    ids=range(-5*m,-5*m+len(z));l1=sum(z);l2=sum(a*a for a in z).sqrt()
    total=dict(Wiener=bound(hreal*l1,nd),L2=bound(hreal*l2,nd),
               Wiener_Hminus2=bound(hreal*sum(a/(1+k*k) for k,a in zip(ids,z)),nd),
               low16=bound(hreal*sum(a for k,a in zip(ids,z) if abs(k)<=16),nd),
               beyond_reference=bound(hreal*sum(a for k,a in zip(ids,z) if abs(k)>m),nd))
    return total
def run(source,out,start,stop,bits):
    ctx.prec=bits
    specfile=here/(source+'.npz');metafile=here/(source+'.json');meta=json.loads(metafile.read_bytes());bounds=meta['knots'];nd=10**25
    raw=np.load(specfile);end=min(meta['slices'],stop);file=here/(out+'.json')
    doc=dict(reference_npz_sha256=sha256(specfile.read_bytes()).hexdigest(),reference_meta_sha256=sha256(metafile.read_bytes()).hexdigest(),precision=bits,
             common_bound_denominator=nd,start=start,stop=end,certified_rows=[],complete=False)
    if file.exists():
        old=json.loads(file.read_text())
        assert all(old[k]==doc[k] for k in ['reference_npz_sha256','reference_meta_sha256','precision','common_bound_denominator','start','stop'])
        doc=old
    for i in range(start+len(doc['certified_rows']),end):
        h=Q(bounds[i+1]-bounds[i],meta['time_scale'])
        z=slab(raw['r'+str(i)],raw['i'+str(i)],meta['spatial_scale'],h,nd);doc['certified_rows'].append(dict(index=i,upper=z))
        doc['complete']=i==end-1
        doc['partial_totals']={k:sum(row['upper'][k] for row in doc['certified_rows']) for k in z}
        temp=file.with_suffix('.tmp');temp.write_text(json.dumps(doc,indent=2));temp.replace(file)
        print(i,float(h),z['Wiener']/nd,z['L2']/nd,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=10**6);p.add_argument('--bits',type=int,default=128)
    a=p.parse_args();run(a.source,a.out,a.start,a.stop,a.bits)

