"""Verified nonautonomous finite Fourier propagators, using dyadic matrix paths and exact-degree quadrature."""
from propagation import np,here,matrix,argparse,json
from certify_residual import polys,combo
from scipy.integrate import solve_ivp
from scipy.fft import dct
from numpy.polynomial.chebyshev import chebval
from flint import arb,acb,acb_mat,acb_poly,ctx
from fractions import Fraction as Q
from hashlib import sha256

def bounded_vec(p,m):
    v=p.coeffs();return v+[acb(0)]*(2*m+1-len(v))
def coeffs(c,j):return c[len(c)//2+j] if abs(j)<=len(c)//2 else 0
def chebweights(x,n):
    T=[arb(1)];d=[arb(0)]
    if n:
        T.append(x);d.append(arb(1))
    for j in range(2,n+1):
        T.append(2*x*T[-1]-T[-2]);d.append(2*T[-2]+2*x*d[-1]-d[-2])
    return T,d

def verified_matrix(P1,P2,invK,M,K,T):
    v=combo(P1,T);w=combo(P2,T);v2=v*v;v3=v2*v
    H=(w*w).left_shift(2*M)-(v2*v2)*arb('.5')
    s=[v*inv for v,inv in zip(bounded_vec(H,4*M),invK)]
    A=acb_poly(s)-(v*w).left_shift(2*M)*5;A=bounded_vec(A,4*M);B=bounded_vec(v2*arb('-2.5'),2*M)
    vc=bounded_vec(v,M);wc=bounded_vec(w,M);c3=bounded_vec(v3,3*M)
    js=range(-K,K+1);rs=[r for r in range(-M-K,M+K+1) if r];D=2*K+1
    Hm=acb_mat(D,len(rs),[coeffs(vc,k-r)*invK[4*M+r] for k in js for r in rs])
    Nm=acb_mat(len(rs),D,[-2*j*j*coeffs(wc,r-j)-acb(0,2*j)*coeffs(c3,r-j) for r in rs for j in js])
    direct=acb_mat(D,D,[(int(-j**4) if k==j else 0)+acb(0,j)*coeffs(A,k-j)-j*j*coeffs(B,k-j) for k in js for j in js])
    return direct+Hm*Nm
def frob_sq(mat):
    return sum(q.real*q.real+q.imag*q.imag for q in mat.entries())
def asc(x,D=2**53):
    return acb(arb(round(float(x.real)*D))/D,arb(round(float(x.imag)*D))/D)
def dyadic_mat(u,D=2**53):
    return acb_mat(u.shape[0],u.shape[1],[asc(v,D) for v in u.flat])
def spectral(mat):
    n=mat.nrows()
    mid=np.array([[complex(float(mat[i,j].real.mid()),float(mat[i,j].imag.mid())) for j in range(n)] for i in range(n)])
    _,s,Vh=np.linalg.svd(mid);V=dyadic_mat(Vh.conj().T)
    eye=acb_mat(np.eye(n,dtype=int).tolist());ss=[arb(round(float(v*v)*2**48))/2**48 for v in s]
    diag=acb_mat(n,n,[ss[i] if i==j else 0 for i in range(n) for j in range(n)])
    H=lambda b:b.conjugate().transpose()
    defect=frob_sq(H(mat)*mat-V*diag*H(V)).sqrt();orth=frob_sq(H(V)*V-eye).sqrt()
    upper=(ss[0]*(1+orth)+defect).sqrt()
    v=acb_mat(n,1,[V[i,0] for i in range(n)])
    lower=(frob_sq(mat*v)/frob_sq(v)).sqrt()
    return lower.lower(),upper.upper()
def rounded(x,scale,lower=False):
    return int(((x.lower()*scale).floor() if lower else (x.upper()*scale).ceil()).unique_fmpz())
def segment(src,out,K,lo,hi,sub,porder,bits):
    ctx.prec=bits;meta=json.loads((here/(src+'.json')).read_bytes());f=np.load(here/(src+'.npz'));D=meta['spatial_scale'];dt=meta['time_scale'];rdeg=meta['degree'];dim=2*K+1
    t=meta['knots'];eye=acb_mat(np.eye(dim,dtype=int).tolist());global_ref=eye;global_err=arb(0);rows=[];outD=10**17
    for i in range(lo,hi):
        cr=f['r'+str(i)];ci=f['i'+str(i)];M=cr.shape[1]-1
        if K>2*M:raise ValueError('cutoff exceeds branch support in inverse-vector table')
        P=polys(cr,ci,D);allc=[bounded_vec(p,M) for p in P];ks=range(-M,M+1)
        P1=[acb_poly([v*acb(0,k) for v,k in zip(row,ks)]) for row in allc]
        P2=[acb_poly([v*(-k*k) for v,k in zip(row,ks)]) for row in allc]
        inv=[acb(0,-arb(1)/k) if k else acb(0) for k in range(-4*M,4*M+1)]
        # The float solver only chooses a reference. Every derivative is independently evaluated below.
        ap=(cr+1j*ci)/D;theta=4*rdeg;nodes=np.cos(np.pi*np.arange(theta+1)/theta)
        vals=np.array([matrix(chebval(x,ap),K)[0] for x in nodes]);Ac=dct(vals,type=1,axis=0)/theta;Ac[[0,-1]]*=.5
        normtime=Q(t[i+1]-t[i],dt*sub);h=arb(normtime.numerator)/normtime.denominator
        for block in range(sub):
            def RHS(s,y):
                x=2*(block+s)/sub-1
                return (float(normtime)*chebval(x,Ac)@y.reshape(dim,dim)).ravel()
            lob=(1-np.cos(np.pi*np.arange(porder+1)/porder))*.5
            chosen=solve_ivp(RHS,(0.,1.),np.eye(dim,dtype=complex).ravel(),method='DOP853',rtol=3e-13,atol=1e-15,t_eval=lob)
            assert chosen.success
            Y=dct(chosen.y.T[::-1].reshape(-1,dim,dim),type=1,axis=0)/porder;Y[[0,-1]]*=.5
            Y=[dyadic_mat(q) for q in Y]
            def comb(sl,fac):
                z=acb_mat(dim,dim)
                for q,v in zip(sl,fac):z+=q*v
                return z
            yp=comb(Y,[arb(1)]*len(Y));ym=comb(Y,[arb((-1)**j) for j in range(len(Y))]);initial=frob_sq(ym-eye).sqrt()
            dd=4*rdeg+porder;accD=arb(0);accA=arb(0)
            for l in range(dd+1):
                xi,wgt=arb.legendre_p_root(dd+1,l,True)
                # xi is the local Chebyshev argument; the original time argument is affine in xi.
                x=(2*block+1+xi)/sub-1
                U,_=chebweights(x,rdeg);V,dV=chebweights(xi,porder)
                A=verified_matrix(P1,P2,inv,M,K,U)*h
                defect=comb(Y,[2*z for z in dV])-A*comb(Y,V)
                accD+=wgt*frob_sq(defect)/2;accA+=wgt*frob_sq(A)/2
            err=(initial+accD.sqrt())*accA.sqrt().exp()
            pre=spectral(global_ref)[1];left=spectral(yp)[1]
            global_err=(left+err)*global_err+err*pre;global_ref=yp*global_ref
            low,up=spectral(global_ref);scale=outD
            row=dict(slab=i,block=block,mean_square_defect_sqrt_upper=rounded(accD.sqrt(),scale),
                     gronwall_integrated_matrix_norm_upper=rounded(accA.sqrt(),scale),local_propagator_error_upper=rounded(err,scale),
                     full_dynamic_norm_lower=rounded(low-global_err,scale,True),full_dynamic_norm_upper=rounded(up+global_err,scale),
                     accumulated_error_upper=rounded(global_err,scale));rows.append(row)
            doc=dict(source=src,sha256=sha256((here/(src+'.npz')).read_bytes()).hexdigest(),start=lo,stop=hi,K=K,substeps=sub,
                     exact_time_interval=[[t[lo],dt],[t[i]*sub+(t[i+1]-t[i])*(block+1),dt*sub]],degree=porder,bits=bits,scale=outD,rows=rows,
                     complete=(i+1==hi and block+1==sub),projected_linearization_only=True)
            dest=here/(out+'.json');tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(doc,indent=2));tmp.replace(dest)
            print(i,block,row['full_dynamic_norm_lower']/scale,row['full_dynamic_norm_upper']/scale,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');p.add_argument('--modes',type=int,default=4)
    p.add_argument('--start',type=int,required=True);p.add_argument('--stop',type=int,required=True);p.add_argument('--sub',type=int,default=1)
    p.add_argument('--degree',type=int,default=15);p.add_argument('--bits',type=int,default=112)
    a=p.parse_args();segment(a.source,a.out,a.modes,a.start,a.stop,a.sub,a.degree,a.bits)

