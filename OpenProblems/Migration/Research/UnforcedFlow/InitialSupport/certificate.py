"""Verify Fourier residuals for the initial supporting line using exact integers.

The FFT only selects the trial coefficients. All reported enclosures use rational
arithmetic on the saved integers, including the angular initial value.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import argparse
import json

here = Path(__file__).resolve().parent
source_name = "initial_angle_coefficients.txt"
table = here.parent / source_name
if not table.is_file():
    table = here.parents[2] / "outputs/open-problems/Migration/Research/UnforcedFlow" / source_name
S = 2**52
B = Q(223,1000)

def angle_coefficients():
    assert sha256(table.read_bytes()).hexdigest()=="d877c223e68ac1077bef1fbd8680355aa0e52b4cbf629f07050c97fd3de7bef8"
    rows = [tuple(map(int,ln.split())) for ln in table.read_text("ascii").splitlines()
            if ln.strip() and not ln.startswith("#")]
    assert [q[0] for q in rows] == list(range(1,501))
    a = {0:(Q(110290786044583,2**46),Q(0))}
    for k,c,s in rows:
        c,s=Q(c,2**46),Q(s,2**46)
        if k==1:
            s+=Q(113680087014457274194441,40564819207303340847894502572032)
        if k==24:
            c+=Q(69782410448738776397108433,10384593717069655257060992658440192)
        a[k]=(c/2,-s/2)
        a[-k]=(c/2,s/2)
    return a

def trials():
    import numpy as np
    N=32768
    theta=np.zeros(N,dtype=complex)
    for k,(r,i) in angle_coefficients().items():
        theta[k]=complex(r,i)
    T=np.exp(1j*(np.fft.ifft(theta)*N).real)
    t=np.fft.fft(T)/N
    n=np.fft.fftfreq(N,1/N)
    h=8*np.fft.fft(T.imag)/N/np.where(n==0,1,1j*n)
    h[0]=0
    hgrid=(np.fft.ifft(h)*N).real
    s=np.fft.fft(np.sqrt(float(B)-hgrid))/N
    def pairs(z,K,real=False):
        data={k:(round(z[k].real*S),round(z[k].imag*S)) for k in range(-K,K+1)}
        if real:
            data[0]=(data[0][0],0)
            for k in range(1,K+1):
                data[-k]=(data[k][0],-data[k][1])
        return [data[k] for k in range(-K,K+1)]
    return dict(tangent=pairs(t,3584),height=pairs(h,3584,True),square=pairs(s,1536,True))

def unpack_int(value, size, width):
    radix=1<<(8*width)
    data=value.to_bytes(width*size,"little",signed=True)
    coeff=[]
    carry=0
    for p in range(0,len(data),width):
        digit=int.from_bytes(data[p:p+width],"little")+carry
        c=(digit+radix//2)%radix-radix//2
        coeff.append(c)
        carry=(digit-c)//radix
    assert pack_int(coeff,width)==value
    return coeff

def pack_int(coeff,width):
    def unsigned(part):
        return int.from_bytes(b"".join(n.to_bytes(width,"little") for n in part),"little")
    return unsigned(max(n,0) for n in coeff)-unsigned(max(-n,0) for n in coeff)

def product(a,b):
    la,lb=len(a),len(b)
    m=max(abs(r)+abs(i) for r,i in a)*max(abs(r)+abs(i) for r,i in b)*min(la,lb)
    width=(m.bit_length()+9)//8
    r,i=(pack_int(c,width) for c in zip(*a))
    u,v=(pack_int(c,width) for c in zip(*b))
    return list(zip(unpack_int(r*u-i*v,la+lb-1,width),unpack_int(r*v+i*u,la+lb-1,width)))

def verify(tables):
    a=angle_coefficients()
    T,H,G=(tables[key] for key in ("tangent","height","square"))
    kt,kh,kg=(len(v)//2 for v in (T,H,G))
    assert all(len(v)%2 for v in (T,H,G))
    assert H[kh]==[0,0] or H[kh]==(0,0)
    for v,K in ((H,kh),(G,kg)):
        assert all(v[K-j][0]==v[K+j][0] and v[K-j][1]==-v[K+j][1] for j in range(K+1))
    D=max(z.denominator for v in a.values() for z in v)
    assert all(D%z.denominator==0 for v in a.values() for z in v)
    ang=[(int(k*a[k][0]*D),int(k*a[k][1]*D)) for k in range(-500,501)]
    def at(v,k):
        K=len(v)//2
        return v[k+K] if abs(k)<=K else (0,0)
    convolution=product(ang,T)
    residual=0
    for k in range(-kt-500,kt+501):
        r,i=at(convolution,k)
        u,v=at(T,k)
        residual+=abs(r-D*k*v)+abs(i+D*k*u)
    angular_residual=Q(residual,D*S)

    # Taylor remainder for exp(i*x) along the real segment is at most |x|^33/33!.
    x=sum(z[0] for z in a.values())
    re=sum((-1)**(j//2)*x**j/factorial(j) for j in range(0,33,2))
    im=sum((-1)**((j-1)//2)*x**j/factorial(j) for j in range(1,33,2))
    start=abs(re-Q(sum(t[0] for t in T),S))+abs(im-Q(sum(t[1] for t in T),S))+abs(x)**33/factorial(33)
    tangent_error=start+7*angular_residual

    residual=0
    for k in range(-max(kt,kh),max(kt,kh)+1):
        hr,hi=at(H,k)
        r,i=at(T,k)
        u,v=at(T,-k)
        # Im(T)_k = (T_k-conj(T_{-k}))/(2i). The mean is removed.
        f,g=(4*(i+v),-4*(r-u)) if k else (0,0)
        residual+=abs(-k*hi-f)+abs(k*hr-g)
    height_derivative_residual=Q(residual,S)

    square=product(G,G)
    residual=0
    for k in range(-max(kh,2*kg),max(kh,2*kg)+1):
        r,i=at(H,k)
        u,v=at(square,k)
        real=(B.numerator*S*S if k==0 else 0)-B.denominator*(S*r+u)
        imag=-B.denominator*(S*i+v)
        residual+=abs(real)+abs(imag)
    square_residual=Q(residual,B.denominator*S*S)
    upper=B+square_residual+7*(16*tangent_error+height_derivative_residual)
    assert upper<Q(224,1000)
    return dict(tangent_residual=angular_residual,initial_value_error=start,tangent_error=tangent_error,
                derivative_residual=height_derivative_residual,square_residual=square_residual,
                unreflected_upper=upper,reflected_lower=Q(9,40)-upper)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--generate",action="store_true")
    args=p.parse_args()
    path=here/"support_witness.json"
    if args.generate:
        path.write_text(json.dumps(trials(),separators=(",",":")),encoding="ascii")
    bounds=verify(json.loads(path.read_bytes()))
    scale=10**15
    for k,v in bounds.items():
        rounded=(v.numerator*scale)//v.denominator if k=="reflected_lower" else -((-v.numerator*scale)//v.denominator)
        print(k,rounded,"/",scale)
