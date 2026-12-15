"""Reconstruct the integer checks for a six-frequency comparison tangent.
NumPy proposes the witnesses. Lean checks the resulting integers.
Output is written
to the directory passed on the command line. The script uses no oracles.
"""
from pathlib import Path
import sys
import numpy as np
seed = [[-1974,8465],[-1111,3180],[-150,1518],[170,403],[170,-275],[-17,0]]

m,d,b=144,20,52
den=2**b
modes=[(2*i+1,256*r,-256*s) for i,(r,s) in enumerate(seed)]


def propose():
    n=32768
    k=np.arange(n)
    x=k*(2*np.pi/n)
    q=sum(c*np.cos(i*x)+s*np.sin(i*x) for i,c,s in modes)/2**20
    tangent=np.exp(1j*q)
    p=np.fft.fft(tangent)/n
    # Take a spectral factor of 3/125 minus the zero-mean height.
    spec=np.fft.rfft(tangent.real)
    spec[0]=0
    spec[1:]/=1j*np.arange(1,len(spec))
    height=np.fft.irfft(spec)
    g=np.fft.fft(np.log(39/500+height))
    g[0]/=2
    g[n//2:]=0
    h=np.fft.fft(np.exp(np.fft.ifft(g)))/n
    def rows(a):
        return [(int(round(z.real*den)),int(round(z.imag*den))) for z in a]
    return rows(np.r_[p[-m:],p[:m+1]]),rows(h[:2*d+1])

def combine(x,y):
    return [tuple(a+b for a,b in zip(p,q)) for p,q in zip(x,y)]

def scale(s,x):return [(s*a,s*b) for a,b in x]
def flip(x):return [(a,-b) for a,b in x[::-1]]
def derivative(x):return [(-(j-len(x)//2)*b,(j-len(x)//2)*a) for j,(a,b) in enumerate(x)]
def pad(x,s):return [(0,0)]*s+x+[(0,0)]*s
def mass(x):return sum(abs(a)+abs(b) for a,b in x)

def conv(x,y):
    t=[(0,0)]*(len(x)+len(y)-1)
    for i,(a,b) in enumerate(x):
        if not (a or b):continue
        for j,(c,d) in enumerate(y):
            r,s=t[i+j]
            t[i+j]=(r+a*c-b*d,s+a*d+b*c)
    return t

def symbols():
    p,h=propose()
    r=[(0,0)]*1001
    for k,c,s in modes:
        r[500+k]=(-(k*c<<68),k*s<<68)
        r[500-k]=(k*c<<68,k*s<<68)
    res=combine(scale(2**89,pad(derivative(p),500)),scale(-1,conv(r,p)))
    v=conv(derivative(h),flip(h))
    cap=combine(scale(-2**51,combine(p,flip(p))),pad(combine(v,flip(v)),m-2*d))
    print("tangent",mass(res)/2**141,"height",mass(cap)/2**104)
    print("origin",sum(a for a,b in p),sum(b for a,b in p))
    print("mean",p[m][0],(p[m+1][0]-p[m-1][0])/2/den,"height zero",-abs(sum(complex(a,b) for a,b in h)/den)**2)
    print("factor input",sum(a for a,b in h),sum(b for a,b in h))
    assert mass(res)*10**8<2**141 and mass(cap)*20000<2**104
    return dict(tan=p,conjTan=flip(p),fac=h,conjFac=flip(h),odeRes=res,capRes=cap)

def num(i):
    return str(i) if i>=0 else "("+str(i)+")"

def table(name,rows):
    defs=[]
    def combine_rows(j,k):
        if j+1==k:
            a,b=rows[j]
            return "(.entry "+num(a)+" "+num(b)+")"
        mid=(j+k)//2
        obj="(.join "+str(mid-j)+" "+combine_rows(j,mid)+" "+combine_rows(mid,k)+")"
        if 24<=k-j<=47:
            key=name+"_"+str(j)
            defs.append("private def "+key+" : Table :=\n  "+obj)
            return key
        return obj
    root=combine_rows(0,len(rows))
    return "\n".join(defs)+"\ndef "+name+" : Table :=\n  "+root

def export(out):
    rows=symbols()
    pieces=["import Migration.SeedFinal",
       "namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target",
       "set_option maxHeartbeats 8000000",
       "/-- Coefficients of cos(kx), sin(kx), to be divided by 2^20. -/\ndef data : List Mode :=\n  ["+
       ",\n   ".join("("+str(i)+", "+str(c)+", "+str(s)+")" for i,c,s in modes)+"]"]
    pieces.extend(table(n,r) for n,r in rows.items())
    pieces.append("end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target")
    out.mkdir(exist_ok=True)
    (out/"TargetTables.lean").write_bytes(("\n\n".join(pieces)+"\n").encode())

if __name__=="__main__":
    export(Path(sys.argv[1]))
