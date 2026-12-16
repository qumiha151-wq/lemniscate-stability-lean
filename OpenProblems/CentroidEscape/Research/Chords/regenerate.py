"""Generate sample polynomial arcs for a symmetric expanding profile.
The statements verified later use only integer coefficients and polynomial residuals."""
from pathlib import Path
from decimal import Decimal as D, getcontext
from hashlib import sha256
import argparse
root=Path(__file__).resolve().parents[2]/"CentroidEscape"
getcontext().prec=74
A=13628813073064658672454049256
B=30117335984742088709449707453
T=74949774015914911233853776057
E=10**28
S=10**44
delta=10**11
def initial(which):
    return [(A+delta*(which==1))*(S//E),0,0,S//4,(B+delta*(which==2))*(S//(16*E)),0,0]
def product(a,b,i):
    return sum(a[l]*b[i-l] for l in range(i+1))
def trial(start,H,n):
    vals=[[s] for s in start]
    x,y,c,d,k,p,m=vals
    sq=[]
    for j in range(n):
        sq.append(product(k,k,j))
        h=H/(j+1)
        f=[4*c[j],4*d[j],-16*product(k,d,j),16*product(k,c,j),4*p[j],
            -32*product(k,sq,j)+(product(x,d,j)-product(y,c,j))/16,x[j]]
        for a,b in zip(vals,f):a.append(h*b)
    return vals
def arcs(N,n,which):
    H=D(T)/(2*N*E)
    r=initial(which)
    start=[D(x)/S for x in r]
    for j in range(N):
        mid=[sum(tt) for tt in trial(start,H,n+10)]
        z=trial(mid,H,n+10)
        start=[sum(tt) for tt in z]
        arc=[]
        for i,tt in enumerate(z):
            q=[round(S*w) for w in tt[:n+1]]
            q[0]+=r[i]-sum(q[::2])+sum(q[1::2])
            r[i]=sum(q)
            arc.append(q)
        yield arc
def conv(x,y):
    z=[0]*(len(x)+len(y)-1)
    for i,v in enumerate(x):
        if v:
            for j,w in enumerate(y):
                z[i+j]+=v*w
    return z
def lin(*pairs):
    z=[0]*max(len(v) for c,v in pairs)
    for c,v in pairs:
        for i,u in enumerate(v):z[i]+=c*u
    return z
def checkarc(N,a):
    x,y,c,d,k,p,m=a
    # 16 S^3 times the vector field at a/S
    f=[lin((64*S*S,c)),lin((64*S*S,d)),lin((-256*S,conv(k,d))),
       lin((256*S,conv(k,c))),lin((64*S*S,p)),
       lin((-512,conv(k,conv(k,k))),(S,conv(x,d)),(-S,conv(y,c))),lin((16*S*S,x))]
    residual=[]
    for q,w in zip(a,f):
        der=[i*u for i,u in enumerate(q)][1:]
        residual.append(lin((2*N*E*16*S*S,der),(-T,w)))
    return residual

def bound(q):
    return max(abs(q[0]-q[2]),abs(q[0]+q[2])+abs(q[1]))+sum(map(abs,q[3:]))

def vec(z):return '!['+', '.join(map(str,z))+']'
def table(v):return '![\n    '+',\n    '.join('['+','.join(map(str,row))+']' for row in v)+']'
head="""noncomputable section
namespace CentroidEscape.Short
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.style.longLine false
"""
names=['Center','Position','Curvature']

def build(j, output=None):
    name=names[j]
    s='import CentroidEscape.ShortChain\n\n'+head+'namespace '+name+'\n'
    r=initial(j)
    s+=f'\ndef v0 : Node := {vec(r)}\n'
    for i,a in enumerate(arcs(24,52,j)):
        assert [sum(q[::2])-sum(q[1::2]) for q in a]==r
        r=list(map(sum,a))
        assert all(sum(map(abs,v))*10**35<=16*T*S**3 for v in checkarc(24,a))
        assert all(1000*bound(q)<=lim*S for q,lim in zip(a,[1500,2300,270,270,210,90]))
        s+=f"""
def arc{i} : Segment := {table(a)}
def v{i+1} : Node := {vec(r)}
theorem check{i} : arc{i}.Valid v{i} v{i+1} := by decide +kernel
"""
    s+='\ntheorem cover : Chain 24 v0 v24 := by\n  have p0 := Chain.start v0\n'
    for i in range(24):
        s+=f'  have p{i+1} := p{i}.append arc{i} check{i}\n'
    s+=f'  exact p24\n\nend {name}\nend CentroidEscape.Short\n#print axioms CentroidEscape.Short.{name}.cover\n'
    target=root/('Short'+name+'.lean')
    data=s.encode()
    if output is not None:
        output.mkdir(parents=True,exist_ok=True)
        (output/target.name).write_bytes(data)
    elif target.read_text(encoding='utf8')!=s:
        raise ValueError('Unexpected table content in '+str(target))
    print(target.name,len(data),sha256(data).hexdigest(),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description="Reproduce the three Lean tables. By default compare with the checked-in files.")
    parser.add_argument("--out",type=Path,help="write generated sources here instead of comparing")
    args=parser.parse_args()
    for j in range(3):build(j,args.out)
