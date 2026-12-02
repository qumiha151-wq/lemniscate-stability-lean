"""Full Fourier residual for one high-order angle predictor."""
import argparse,json
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from first_angle_slab import Fourier,U,arb,acb,ctx,upper,moment,primitive_columns,real

def spatial_cut(v,num):
    if v.d<=num:return v
    j=v.d-num
    return Fourier(num,[v.p[i] for i in range(j,j+2*num+1)])

def coeff(a,b,j):
    lo=max(0,j+1-len(b));hi=min(j+1,len(a))
    out=None
    for r in range(lo,hi):
        p=a[r]*b[j-r]
        out=p if out is None else out+p
    return out if out is not None else Fourier(0,[0])

def abs_sum(v,ord=0):
    total=arb(0)
    for k in range(2*v.d+1):
        total+=abs(v.p[k])*abs(k-v.d)**ord
    den=10**70
    return round_ball_up(total,den)

def round_ball_up(x,den):
    mantissa,exponent=x.upper().man_exp()
    return upper(Q(int(mantissa))*Q(2)**int(exponent),den)

def input_center(raw):
    g=json.loads(raw)
    D=g['denominator'];cl=g['closure'];d=g['degree'];r0=cl['center_denominator'];ca,cb=cl['center_numerators']
    zz=[acb(arb(a)/(2*D),-arb(b)/(2*D)) for a,b in zip(g['cosine'],g['sine'])]
    assert g['correction_basis']==[['sin',1],['cos',24]] and g['initial_arclength_scale']==8
    zz[0]+=acb(0,-arb(ca)/(2*r0));zz[23]+=arb(cb)/(2*r0)
    return Fourier(d,[t.conjugate() for t in reversed(zz)]+[arb(g['constant'])/D]+zz), Q(2,cl['exact_root_box_radius_denominator'])

def slab(initial,data,deg,cut,ell):
    h=ell**4;d=initial.d;y=[initial]
    vs=[];ws=[];v2=[];w2=[];v4=[];Hs=[];N=[]
    mass=Q(0);P=Q(0);Q2=Q(0);res=Q(0);res_terms=[]
    for j in range(5*deg+1):
        if j<len(y):
            vs.append(y[j].deriv(1));ws.append(y[j].deriv(2))
            if j:P+=abs_sum(vs[-1]);Q2+=abs_sum(ws[-1]);mass+=abs_sum(y[j])
        if j<=2*deg:
            v2.append(coeff(vs,vs,j));w2.append(coeff(ws,ws,j))
        if j<=4*deg:
            v4.append(coeff(v2,v2,j))
            H=(v4[j]*Q(-1,2))
            if j<len(w2):H=H+w2[j]
            Hs.append(H.primitive())
        N.append(coeff(v2,ws,j)*Q(-5,2)+coeff(vs,Hs,j))
        rhs=N[j]
        if j<len(y):rhs=rhs+y[j].deriv(4)*(-1)
        scale=rhs*h
        if j<deg:
            y.append(spatial_cut(scale,cut)*Q(1,j+1))
            # By definition of the predictor, modes up to the cutoff cancel exactly.
            if scale.d>cut:
                tail=arb(0)
                for s in range(2*scale.d+1):
                    if abs(s-scale.d)>cut:tail+=abs(scale.p[s])
                unit=10**72
                defect=round_ball_up(tail,unit)
            else:defect=Q(0)
        else:
            defect=abs_sum(scale)
        res+=defect;res_terms.append(str(upper(defect,10**40)))
    v,w=vs[0],ws[0]
    A=(v*w)*(-5)+Hs[0];B=v2[0]*Q(-5,2);v3=v*v2[0]
    V,W,V2,V3,An,Bn=[abs_sum(x) for x in (v,w,v2[0],v3,A,B)]
    J=max(8192,v3.d+1024)
    def symcap(x):
        c=x.coeff_caps()
        return [max(a,b) for a,b in zip(c,c[::-1])]
    pw=primitive_columns(symcap(w),J);p3=primitive_columns(symcap(v3),J)
    assert J>max(1/ell,v3.d,w.d)
    lin=max((An+2*V*V3/(J-v3.d))/J**3+(Bn+2*V*W/(J-w.d))/J**2,
        max(h*(j*(An+2*V*p3[j])+j*j*(Bn+2*V*pw[j]))/max(1,h*j**4) for j in range(J+1)))
    result=None
    for mul in (Q(6,5),Q(3,2),Q(2),Q(3),Q(4),Q(6),Q(10),Q(25)):
        r=upper(mul*(res+data),10**65)
        p=P+r/ell;q=Q2+r/ell**2
        da=5*(V*q+W*p+p*q)+2*W*q+q*q+(4*V3*p+6*V2*p**2+4*V*p**3+p**4)/2
        db=Q(5,2)*(2*V*p+p*p)
        da+=2*(p*V3+(V+p)*(3*V2*p+3*V*p**2+p**3))
        db+=2*(p*W+(V+p)*q)
        lip=lin+ell**3*da+ell**2*db
        if res+data+lip*r<r:
            rate=(W+q)**2+((V+p)**4)/2
            clk=h*rate
            result=dict(angle_error_sup=str(r),operator_initial=str(upper(lin)),
                        operator_full=str(upper(lip)),invariance_ratio=str(upper((res+data)/r+lip)),
                        physical_time_lower=str((8**4)*h*(1-4*upper(clk))),log_scale_upper=str(upper(clk)))
            break
    out=dict(normalized_time=str(h),ell=str(ell),degree_time=deg,
        retained_max_mode=cut,full_residual_mode_bound=5*max(d,cut),time_scaled_full_residual_upper=str(upper(res,10**55)),
        time_scaled_residual_by_power=res_terms,angle_change_of_reference_upper=str(upper(mass)),
        derivative_changes=[str(upper(P)),str(upper(Q2))],result=result)
    value=y[0]
    for coeff_y in y[1:]:value=value+coeff_y
    return out,value

def run(path,deg,cut,ell):
    raw=path.read_bytes();ctx.prec=260
    initial,data=input_center(raw)
    out,_=slab(initial,data,deg,cut,ell)
    return dict(input_sha256=sha256(raw).hexdigest(),**out)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('--degree',type=int,default=5)
    p.add_argument('--cut',type=int,default=900);p.add_argument('--ell',type=Q,default=Q(7,16384));p.add_argument('--output',type=Path)
    a=p.parse_args();o=run(a.input,a.degree,a.cut,a.ell);st=json.dumps(o,indent=2)+'\n'
    print(json.dumps({k:o[k] for k in ['normalized_time','time_scaled_full_residual_upper','result']}),flush=True)
    if a.output:a.output.write_bytes(st.encode())
    if o['result'] is None:raise SystemExit(1)

