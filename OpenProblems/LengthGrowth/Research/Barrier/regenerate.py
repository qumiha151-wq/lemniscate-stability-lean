"""Generate a candidate only. The independent checks use exact integer arithmetic."""
from pathlib import Path
import re,sys,time
here=Path(__file__).resolve().parent
from flint import arb, arb_poly,ctx
ctx.prec=240
start=time.monotonic()
q=2**128
p0=-809035527403023281106366189113116557190
w0=39144488583636033607224698318675318085
w1=-1473659*2**88
w2=-181365*2**88
a1=-33079*2**88
a2=-1691909*2**88
u0=[0,p0,0,0,0,a1,0,0,0,a2,0,0]
M,D=4,72
B=2**248
def piece(y,i):
    c=[[u] for u in y]
    k,p,f,g=c[:4]
    v=c[4:8]
    w=c[8:12]
    r=c[-1]
    k2=[];mu=[]
    for n in range(D):
        def prod(a,b):
            return sum(x*z for x,z in zip(a,b[::-1]))//B
        t=B if n==0 else 0
        k2.append(prod(k,k))
        score=(prod(k2,k2)-3*k2[n]+9*t//4+prod(f,f)+prod(g,g))//4
        mu.append(score+t//3+t//9+t//1000)
        rhs=[p[n],f[n]-prod(k,k2)//2,w0*t//q+prod(k,g),t//2-prod(k,f)]
        for (a,b,h,j),ww in [(v,w1),(w,w2)]:
            rhs.extend([b[n],h[n]-3*prod(a,k2)//2,ww*t//q+prod(a,g)+prod(k,j),-prod(a,f)-prod(k,h)])
        rhs.append(prod(mu,r)+1024*9*sum(prod(a,a) for a in v+w)//10**16+4*t//10**24)
        for row,u in zip(c,rhs):row.append(u//((n+1)*M))
    return [sum(u) for u in c],[arb_poly([arb(a)/B for a in row]) for row in c]
def make_mesh():
    y=[v*B//q for v in u0]+[4*B//10**24]
    pieces=[]
    for i in range(48*M):
        y,p=piece(y,i)
        pieces.append(p)
        if i%32==31:print(i+1,round(time.monotonic()-start,2),flush=True)
    return pieces
def fourier(pieces,L,c=16):
    cts=[(arb(j)/L).cos_pi().mid() for j in range(2*L)]
    ys=[]
    for j in range(L+1):
        u=(cts[j]+1)/2
        s=M*u*(c+(48-c)*u)
        i=min(48*M-1,max(0,int(float(s))))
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
            here.parents[1] / "LengthGrowth/Barrier/Coefficients.lean")
    text = path.read_text(encoding="utf-8")
    raw = re.findall(r"def c(\d+) : List ℤ := \[([^]]+)\]", text)
    rows = [[int(z.strip(), 0) for z in s.split(",")] for i, s in raw]
    scalars = [int(n) for n in re.findall(r" : Lines := ⟨[^⟩]+, (-?\d+)⟩", text)]
    coeffs = fourier(make_mesh(), 768, 16)
    values = []
    for i, c in enumerate(coeffs):
        cap = 576 if i < 4 else (464 if i < 12 else 352)
        a = [(z*q + B//2)//B for z in c[:cap+1]]
        a[0] = (u0[i] if i < 12 else 4*q//10**24) - 2*sum(a[2::2]) + 2*sum(a[1::2])
        values.append([a[0]] + [2*z for z in a[1:]])
    if rows != values or scalars != [2*z for z in (w0, w1, w2)]:
        raise SystemExit("The proposal differs from the Lean input.")
    print("All 6,381 coefficients and three constants match the Lean source.")


if __name__ == "__main__":
    compare()
