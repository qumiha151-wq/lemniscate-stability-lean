"""An a posteriori angular Duhamel slab from a certified constant-speed closed input."""
from fractions import Fraction as Q
from pathlib import Path
import argparse,json,sys
from hashlib import sha256
try:
    from flint import acb,arb,acb_poly,fmpz_poly,ctx
except ImportError:
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'pydeps'))
    from flint import acb,arb,acb_poly,fmpz_poly,ctx
U=10**9
S=2**36

def real(q):return arb(q.numerator)/q.denominator
def ceiling(q):return -(-q.numerator//q.denominator)
def upper(q,den=10**14):return Q(ceiling(q*den),den)

class Fourier:
    def __init__(self,d,p):self.d=d;self.p=acb_poly(p)
    def __mul__(self,b):
        if isinstance(b,Fourier):return Fourier(self.d+b.d,self.p*b.p)
        return Fourier(self.d,self.p*real(Q(b)))
    def __add__(self,b):
        if self.d<b.d:return b+self
        if self.d==b.d:return Fourier(self.d,self.p+b.p)
        return Fourier(self.d,self.p+acb_poly([0]*(self.d-b.d)+b.p.coeffs()))
    def deriv(self,j):
        return Fourier(self.d,[self.p[i]*acb(0,i-self.d)**j for i in range(2*self.d+1)])
    def primitive(self):
        return Fourier(self.d,[self.p[i]/acb(0,i-self.d) if i!=self.d else 0 for i in range(2*self.d+1)])
    def coeff_caps(self):
        return [int((abs(self.p[i]).upper()*U).ceil().unique_fmpz()) for i in range(2*self.d+1)]

def moment(caps,j=0):
    m=len(caps)//2
    return Q(sum(a*abs(i-m)**j for i,a in enumerate(caps)),U)

def primitive_columns(caps,J):
    m=len(caps)//2
    inv=[(S+abs(k)-1)//abs(k) if k else 0 for k in range(-m,J+m+1)]
    quad=fmpz_poly(list(reversed(caps)))*fmpz_poly(inv)
    return [Q(int(quad[j+2*m]),U*S) for j in range(J+1)]

def replay(path):
    raw=path.read_bytes();g=json.loads(raw);ctx.prec=150
    d=g['denominator'];n=g['degree'];corr=g['closure']
    z=[acb(arb(x)/(2*d),-arb(y)/(2*d)) for x,y in zip(g['cosine'],g['sine'])]
    rd=corr['center_denominator'];a,b=corr['center_numerators']
    assert g['correction_basis']==[['sin',1],['cos',24]] and g['initial_arclength_scale']==8
    z[0]+=acb(0,-arb(a)/(2*rd));z[23]+=arb(b)/(2*rd)
    y=Fourier(n,[t.conjugate() for t in reversed(z)]+[arb(g['constant'])/d]+z)
    v=y.deriv(1);w=y.deriv(2);v2=v*v;v3=v2*v
    H=(w*w+(v2*v2)*Q(-1,2)).primitive()
    A=(v*w)*(-5)+H;B=v2*Q(-5,2)
    F=y.deriv(4)*(-1)+(B*w)+v*H
    vc,wc,c2,c3,ac,bc,fc=[x.coeff_caps() for x in (v,w,v2,v3,A,B,F)]
    V,W,V2,V3,An,Bn=map(moment,(vc,wc,c2,c3,ac,bc))
    J=8192
    p3=primitive_columns(c3,J);pw=primitive_columns(wc,J)
    # Real input makes reflected Fourier coefficient magnitudes equal. Max of the
    # two independently rounded caps handles a difference in enclosure widths.
    if c3!=c3[::-1] or wc!=wc[::-1]:
        p3=primitive_columns([max(x,y) for x,y in zip(c3,c3[::-1])],J)
        pw=primitive_columns([max(x,y) for x,y in zip(wc,wc[::-1])],J)
    G=[j*(An+2*V*p3[j])+j*j*(Bn+2*V*pw[j]) for j in range(J+1)]
    dim=len(fc)//2
    linearF=sum(Q(c,U)*G[abs(j-dim)] for j,c in enumerate(fc))
    fp,fpp,f4=[moment(fc,j) for j in (1,2,4)]
    def difference(P,Q2):
        da=5*(V*Q2+W*P+P*Q2)+2*W*Q2+Q2**2
        da+=(4*V3*P+6*V2*P**2+4*V*P**3+P**4)/2
        db=Q(5,2)*(2*V*P+P**2)
        da+=2*(P*V3+(V+P)*(3*V2*P+3*V*P**2+P**3))
        db+=2*(P*W+(V+P)*Q2)
        return da,db
    winners=[]
    for ell in sorted({Q(j,32768) for j in range(4,22)},reverse=True):
        h=ell**4
        if J<1/ell:continue
        # For j>J both products use the lower bound j-degree in the primitive.
        tail=(An+2*V*V3/(J-v3.d))/J**3+(Bn+2*V*W/(J-w.d))/J**2
        lin=max(tail,max(h*g/max(1,h*j**4) for j,g in enumerate(G)))
        u,q=h*fp,h*fpp
        da,db=difference(u,q)
        res=h*(f4+linearF)+da*u+db*q
        data0=Q(2,10**100)
        assert corr['exact_root_box_radius_denominator']==10**100
        for mul in (Q(21,20),Q(6,5),Q(3,2),Q(2),Q(3),Q(5),Q(8)):
            r=upper(mul*(data0+h*res),10**24)
            P=u+r/ell;Q2=q+r/ell**2
            a1,a2=difference(P,Q2)
            lip=lin+ell**3*a1+ell**2*a2
            if data0+h*res+lip*r<r:
                clock=h*((W+Q2)**2+Q(1,2)*(V+P)**4)
                winners.append(dict(normalized_time=str(h),spatial_length=str(ell),
                    physical_reference_time=str(8**4*h),angular_ball=str(r),
                    linear_operator_upper=str(upper(lin)),full_lipschitz_upper=str(upper(lip)),
                    radius_ratio=str(upper((data0+h*res)/r+lip)),log_scale_change_upper=str(upper(clock)),
                    angular_reference_change_upper=str(upper(h*moment(fc))),
                    physical_time_lower_factor= '1-4*log_scale_change_upper'))
                break
    assert winners
    winners=winners[:1]
    return dict(input_sha256=sha256(raw).hexdigest(),initial_error='2/10^100',
        initial_wiener_caps={k:str(upper(x,10**4)) for k,x in zip(['v','w','v^2','v^3','A','B','F'],[V,W,V2,V3,An,Bn,moment(fc)])},
        max_input_mode_in_explicit_linear_bound=J,verified_slabs=winners)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('--output',type=Path)
    a=p.parse_args();o=replay(a.input);s=json.dumps(o,indent=2)+'\n';print(s,end='')
    if a.output:a.output.write_bytes(s.encode())

