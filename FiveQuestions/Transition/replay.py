"""Auxiliary rational checks for the fixed frozen-passage certificate."""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys

def check():
    h=F(1,16)
    k,v,f,g=([F(x)] for x in (10,31,3,3))
    u=[]
    def coef(a,b,n):
        return sum(a[i]*b[n-i] for i in range(n+1))
    for n in range(13):
        u.append(coef(k,k,n)/2)
        for a,b in zip((k,v,f,g),(v[n],f[n]+coef(k,u,n),coef(k,g,n),coef(k,f,n))):
            a.append(F(1001,1000)*b*h/(n+1)+F(1,10**5))
    for a,m in zip((k,v,f,g),(14,80,7,7)):
        assert sum(a)<m
    e=F(1,4)
    t=F(1,224)
    assert 8*t<F(18,100)
    assert t*(1+F(3,16)*(14+e/8)**2)<F(18,100)
    assert t*(14+(7+e)/8)<F(18,100)
    gamma=lambda n:F(n,2**53-n)
    assert 6*87*gamma(160)<F(1,10**11)
    assert 512*gamma(2400)<F(1,2**32)
    assert (14**3+7)*gamma(160)<F(1,2**34)
    for m,m1,j,target in [(F(77,100),F(21,10),5,F(41,10000)),(2,2,4,F(38,1000))]:
        a=F(93,50)
        b=F(j,2)
        p20=20**(j//2)*(F(447,100) if j%2 else 1)
        p19=F(1978,100)**(j//2)*(F(4447,1000) if j%2 else 1)
        assert p20**2<=20**j and p19**2<=F(1978,100)**j
        assert a*m/p20+(F(708,1000)*m+a*(m1+b*m))/(F(57,100)*b*p19)<target
    print("Rational checks passed.",flush=True)

if __name__=="__main__":
    check()
    if len(sys.argv)>1:
        subprocess.run([str(Path(sys.argv[1]).resolve())],check=True)
