"""Construct trial coefficients. No floating point data are trusted by the checker."""
from pathlib import Path
from fractions import Fraction as Q
import sys,time
import re
here=Path(__file__).resolve().parent
from flint import arb,arb_poly,ctx
ctx.prec=272
start=time.monotonic()
B=2**256
q=2**143
a=Q('1.3628813073064658672454049256')
b=Q('3.0117335984742088709449707453')
T=Q(15,2)
s=Q('7.4949774015914911233853776057')/T
col=[[26879,-106378,-45717],[393032,611398,538718],[108318,-103578,150848]]
def rnd(v):return round(v*q)
omega=[rnd(s**4)]+[rnd(Q(c,10**6)) for _,_,c in col]
u0=[rnd(s*b),0,rnd(a*s**3),0,0]
for k,f,c in col:u0.extend([rnd(Q(k,10**6)),0,rnd(Q(f,10**6)),0,0])
M,D=16,80
def piece(y):
    c=[[u] for u in y]
    k,p,F,G,H=c[:5]
    k2=[]
    for n in range(D):
        def prod(a,b):return sum(x*z for x,z in zip(a,b[::-1]))//B
        d=B//q if n==0 else 0
        k2.append(prod(k,k))
        rhs=[p[n],F[n]-prod(k,k2)//2,prod(k,G),omega[0]*d-prod(k,F),k[n]]
        for j in range(1,4):
            r,t,z,w,_=c[5*j:5*(j+1)]
            rhs.extend([t[n],z[n]-3*prod(k2,r)//2,prod(r,G)+prod(k,w),omega[j]*d-prod(r,F)-prod(k,z),r[n]])
        for row,t in zip(c,rhs):row.append(t//((n+1)*M))
    return [sum(u) for u in c],[arb_poly([arb(x)/B for x in row]) for row in c]
def make_mesh():
    y=[t*(B//q) for t in u0]
    pieces=[]
    for i in range(int(T*M)):
        y,Y=piece(y)
        pieces.append(Y)
    print('end', [v/B for v in y],round(time.monotonic()-start,2),flush=True)
    return pieces
def fourier(pieces,L):
    cts=[(arb(j)/L).cos_pi().mid() for j in range(2*L)]
    ys=[]
    for j in range(L+1):
        u=(cts[j]+1)/2
        s=120*u
        i=min(119,max(0,int(float(s))))
        ys.append([P(s-i).mid() for P in pieces[i]])
    value=[]
    for y in zip(*ys):
        coeff=[]
        for n in range(L+1):
            a=((y[0]+(-1)**n*y[-1])/2+sum(y[j]*cts[j*n%(2*L)] for j in range(1,L)))/L
            coeff.append(int((a*B+arb(1)/2).mid().floor().unique_fmpz()))
        value.append(coeff)
    return value

def compare():
    path = (Path(sys.argv[1]) if len(sys.argv) > 1 else
            here.parents[1] / "CentroidEscape/Intrinsic/Coefficients.lean")
    text = path.read_text(encoding="utf-8")
    raw = re.findall(r"def row(\d+) : List ℤ := \[([^]]+)\]", text)
    rows = [[int(z.strip(), 0) for z in s.split(",")] for i, s in raw]
    scalars = [int(n) for n in re.findall(r" : Lines := ⟨[^⟩]+, (-?\d+)⟩", text)]
    coeffs = fourier(make_mesh(), 448)
    values = []
    # The first entry contributes twice. Scalar constants have denominator 2*q.
    for i, c in enumerate(coeffs):
        a = [(z*q + B//2)//B for z in c[:313 if i < 5 else 185]]
        a[0] = u0[i] - 2*sum(a[2::2]) + 2*sum(a[1::2])
        values.append([a[0]] + [2*z for z in a[1:]])
    if rows != values or scalars != [2*z for z in omega]:
        raise SystemExit("The proposal differs from the Lean data.")
    print("All 4,340 coefficients and four constants match the Lean source.")


if __name__ == "__main__":
    compare()
