"""Geometric closure corrections and a preliminary weighted normal forcing estimate."""
from radau_full import np,here,json,argparse,complete,seedpath,initial_coefficients
from fractions import Fraction as Q
from math import pi,sqrt,exp
def constants():
    lo=Q(99,100);hi=Q(101,100);g=Q(1,100)
    e=1/lo;c=hi/lo**3;ct=1/lo**3+3*hi/lo**5;ctt=ct+g*(6/lo**5+15*hi/lo**7)
    coeff=[hi*(5/lo**6+1/lo**2),3*e**2*ct+c/lo**4,
           e**2*ctt+g*ct/lo**4+hi/lo**9*((hi+1)+8*hi**7)/2,e]
    assert all(x<y for x,y in zip(coeff,[7,16,12,Q(102,100)]))
    return coeff
def true_initial(z):
    seed=json.loads(seedpath.read_bytes());R,I,D=initial_coefficients(seed);tot=Q(0);sq=Q(0)
    for k in range(max(len(R),len(z))):
        v=z[k] if k<len(z) else 0j
        ex=Q(int(R[k]),D) if k<len(R) else Q(0);ey=Q(int(I[k]),D) if k<len(I) else Q(0)
        x=abs(Q.from_float(float(v.real))-ex);y=abs(Q.from_float(float(v.imag))-ey);mult=1 if k==0 else 2
        tot+=mult*(x+y);sq+=mult*(x*x+y*y)
    return float(tot+2*Q(1,seed['closure']['exact_root_box_radius_denominator'])),sqrt(float(sq))+2/seed['closure']['exact_root_box_radius_denominator']
def rates(A):
    cap=np.sum(abs(A.real)+abs(A.imag),axis=0);k=np.arange(len(cap),dtype=float)
    e1=sum(2*k*cap);e2=sum(2*k*k*cap)
    l1=sqrt(2*np.sum((k*cap)**2));l2=sqrt(2*np.sum((k*k*cap)**2));l3=sqrt(2*np.sum((k**3*cap)**2))
    return 7*l3+16*e1*l2+12*e1**2*l1+1.02*(e2*l2+.5*e1**3*l1+e1*l2)
def budget(tag,ric,src,out):
    constants();path=json.loads((here/(tag+'.json')).read_bytes());M=json.loads((here/(src+'.json')).read_bytes())
    RR=json.loads((here/(ric+'.json')).read_bytes())['rows'];L=np.array([Q(q['root_num'],q['root_den'])**4*Q(M['knots'][q['i']+1]-M['knots'][q['i']],M['time_scale']) for q in RR],dtype=float)
    cum=np.cumsum(L[::-1])[::-1];rows=[];tip=0.;weighted=0.;weighted_ext=0.;base=0.;largest=0.
    for rr in path['rows']:
        i=rr['i'];raw=np.load(here/(tag+'_slabs')/('s%03d.npz'%i))
        for q in rr['sub']:
            j=q['sub'];s=str(j);left=raw['left'+s];right=raw['right'+s];tail=raw['tail'+s];a=complete(left,right,tail)
            sc=complete(raw['scalar_left'+s],raw['scalar_right'+s],raw['scalar_tail'+s]).real;mod=abs(sc[1:,0]).sum();low=8*exp(sc[0,0]-mod);hi=8*exp(sc[0,0]+mod)
            if i==0 and j==0:
                initW,init2=true_initial(left);tip=8*init2
                # ||D f||_infty <= (pi/sqrt(3))*||f||_2.
                base=8*pi/sqrt(3)*init2*exp(cum[0])
            tip+=hi*q['L2'];g=tip/low;largest=max(largest,g)
            budget0=hi*q['L2'];closing=hi*q['h']*g*rates(a)
            leftfrac=float(Q(*q['begin']));weight=exp(cum[i]-leftfrac*L[i])
            weighted+=weight*budget0;weighted_ext+=weight*closing
            rows.append(dict(i=i,sub=j,weight=weight,estimated_g=g,angle=budget0,closure=closing))
    result=dict(source=tag,riccati=ric,normal_initial_W=initW,normal_initial_L2=init2,initial_amplified=base,largest_closure=largest,
                weighted_angular=weighted,weighted_closure=weighted_ext,weighted_including_initial=weighted+weighted_ext+base,rows=rows,
                diagnostic_only=True,variable_arclength_measure_factor_included=False,reference_square_completion_only=True)
    (here/(out+'.json')).write_text(json.dumps(result,indent=2));print({k:v for k,v in result.items() if k not in ('rows',)})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('riccati');p.add_argument('ref');p.add_argument('out');a=p.parse_args();budget(a.tag,a.riccati,a.ref,a.out)

