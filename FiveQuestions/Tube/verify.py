"""Integer polynomial certificates for six support periods. Python 3.9+."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

S = 10**92
S2 = S*S
M = 90
R = 10
def atan_inv(m):
    return sum((Q((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(104)), Q())
PI = 16*atan_inv(5)-4*atan_inv(239)

def check(ok, what):
    if not ok:
        raise ArithmeticError(what)

def det(A):
    n = len(A)
    if n == 0:
        return 1
    return sum((-1)**j * v * det([r[:j]+r[j+1:] for r in A[1:]])
               for j,v in enumerate(A[0]))

def cof(A,i,j):
    return (-1)**(i+j)*det([r[:j]+r[j+1:] for k,r in enumerate(A) if k != i])

def inverse(A):
    d = det(A)
    return [[Q(cof(A,j,i),d) for j in range(len(A))] for i in range(len(A))]

def dot(a,b,n):
    return sum(x*y for x,y in zip(a,b[n::-1]))

def piece(W,L,N,m):
    # W is the value column, four columns of the flow and the b column.
    C = [[[x] for x in col] for col in W]
    k,v,f,g,a = C[0]
    sq = []
    for n in range(m):
        sq.append(dot(k,k,n))
        h = N*(n+1)*S
        k.append(L*v[n]//h)
        v.append(L*(2*S2*f[n]-dot(k,sq,n))//(2*S2*h))
        f.append(L*dot(k,g,n)//(S*h))
        g.append(L*(S2*(n==0)-dot(k,f,n))//(S*h))
        a.append(L*k[n]//h)
        for i in range(1,len(W)):
            x,y,u,w,t = C[i]
            x.append(L*y[n]//h)
            y.append(L*(2*S2*u[n]-3*dot(x,sq,n))//(2*S2*h))
            u.append(L*(dot(x,g,n)+dot(k,w,n)-S2*(i==5 and n==0))//(S*h))
            w.append(-L*(dot(x,f,n)+dot(k,u,n))//(S*h))
            t.append(L*x[n]//h)
    return C

def run(P,N):
    m=M
    K,D,L=P
    W = [[K,0,D,0,0]] + [[S*(i==j and i<4) for i in range(5)] for j in range(5)]
    bounds=[0]*3
    weights=[R**i for i in range(m+1)]
    for _ in range(N):
        C=piece(W,L,N,m)
        W=[[sum(a) for a in c] for c in C]
        for j,c in enumerate(C):
            for a in c:
                bounds[j!=0]=max(bounds[j!=0],sum(map(abs,a)))
                bounds[2]=max(bounds[2],sum(abs(x)*w for x,w in zip(a,weights)))
    return [[Q(t,S) for t in x] for x in W], [(n+S-1)//S for n in bounds]

def even(B):
    k,v,f,g,a=B[0]
    speed=[v,f-k**3/2,k*g,1-k*f,k]
    return [[B[1][j],B[3][j],speed[j]] for j in [1,3,4]]

def defect(B,target):
    return [B[0][1],B[0][3],B[0][4]-target*PI]

TARGETS = (1,-1,2,-2,Q(1,6),0)
OLD = [
    ("0.38115134452992677","0.4758951071838589","5.678811926179485"),
    ("1.6742848235233003","1.993803785930267","6.498190601749599"),
    ("1.1202356876920174","1.3504867971136052","8.22362224888693"),
    ("1.699753926571124","2.0225831990076477","9.012006798306977"),
    ("2.721011746495837","2.3996269478895877","2.5176639590121384")]

def identify(i,p):
    if i < 5:
        d,k,l = map(Q,OLD[i])
        check(max(abs(t-z) for t,z in zip(p,[k,d,l]))+Q(1,10**45)<Q(1,2**40),'box')
    else:
        k,d,l=p
        small=Q(1,10**50)
        check((d-small)**4<Q(15,2)<(d+small)**4,'d')
        check(abs(k*d-3)<small,'k')
        from math import comb
        s=sum(Q(comb(2*j,j)**2,32**j) for j in range(202))
        check(abs(2*l*l-(d*PI*s)**2)<small,'ell')

def fmt(t):
    return ('-' if t<0 else '')+str(abs(t)//1)+'.%05d'%int((abs(t)%1)*10**5)

def verify(data):
    i,P=data
    p=[Q(t,S) for t in P]
    K,D,L=p
    check(all(Q(1,10)<x<10 for x in p),'center')
    check(abs(D-K**3/2)>Q(1,10),'section')
    identify(i,p)
    N=round(25*L)
    check(1<=N<=250,'N')
    W,bounds=run(P,N)
    check(all(x<=y for x,y in zip(bounds,[10,100,1000])),'norms')
    check(max(map(abs,defect(W,TARGETS[i])))<Q(1,10**78),'defect')
    E=even(W)
    H=[[W[c][r] for c in [4,5]] for r in [0,2]]
    check(max(sum(map(abs,row)) for row in inverse(E))<10000,'inverse')
    check(max(abs(z) for row in E+H for z in row)<=100,'entries')
    Y=[[W[j+1][r] for j in range(4)] for r in range(4)]
    tr=sum((-1)**(a+b)*Y[a][b]*cof(Y,a,b) for a in range(4) for b in range(4))
    check(abs(det(E))>Q(1,4) and abs(det(H))>Q(1,4),'rank')
    check(tr<-Q(1,4) or tr>Q(17,4),'spectrum')
    return ' '.join([str(i),str(N),*map(str,bounds),fmt(det(E)),fmt(det(H)),fmt(tr)])

if __name__=='__main__':
    import concurrent.futures as cf
    C=json.loads(Path(__file__).with_name('centers.json').read_text(encoding='utf-8'))
    check(len(C)==6 and all(len(row)==3 and all(type(x)==int for x in row) for row in C),'input')
    print('id N norm_z norm_d norm_10 det_even det_odd tr_full')
    with cf.ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        for line in pool.map(verify,enumerate(C)):
            print(line,flush=True)
