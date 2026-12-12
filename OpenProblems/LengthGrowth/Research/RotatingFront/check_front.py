"""Run with python -B check_front.py from this directory. No third-party packages."""
from front_data import *

if not __debug__:
    raise RuntimeError("assertions must be enabled")

# Matrix centers are integers at scale unit. The error is a radius in the
# induced infinity norm, expressed at the same scale.
precision = 768
unit = 1 << precision
block = 4

def product(X,Y):
    A,r=X
    B,s=Y
    v=norm(A)*s+norm(B)*r+r*s
    return (mm(A,B,precision), (v>>precision)+1+len(B[0]))

def difference(X,Y):
    return (sub(X[0],Y[0]),X[1]+Y[1])

def upper(X):
    return norm(X[0])+X[1]

def named_bound(name, value):
    print(f"{name} <= {(value+unit-1)//unit}",flush=True)

def inverse(X):
    C=inv2(X[0],precision)
    r=upper(difference((eye(2,unit),0),product(X,(C,0))))
    assert 2*r < unit
    return C, ((2*norm(C)*r)>>precision)+1

def bound_green(mats,B):
    assert len(mats)==count and count%block==0
    assert max(norm(A) for A in mats)<=3*q
    I=(eye(5,unit),0)
    W=[([[line[1],line[4]] for line in I[0]],0)]
    coarse=[]
    for i in range(0,count,block):
        a=I
        for A in mats[i:i+block]:
            a=product((lift(A,precision-bits),0),a)
        coarse.append(a)
        W.append(product(a,W[-1]))
    Q=[(lift(B,precision-bits),0)]
    for a in reversed(coarse):
        Q.append(product(Q[-1],a))
    Q.reverse()
    H=inverse(product(Q[0],W[0]))
    Z=[product(w,H) for w in W]
    end=max(upper(z) for z in Z)
    green=0
    for j,qj in enumerate(Q):
        prop=I
        for i,zi in enumerate(Z):
            D=product(zi,qj)
            if i>=j:
                if i>j:
                    prop=product(coarse[i-1],prop)
                D=difference(prop,D)
            green=max(green,upper(D))
    named_bound("coarse Green",green)
    named_bound("coarse terminal",end)
    amp=3**(block-1)
    full=amp*amp*green+amp*unit
    terminal_bound=amp*end
    named_bound("all Green",full)
    named_bound("all terminal",terminal_bound)
    assert full<=10**4*unit and terminal_bound<=30*unit

def verify():
    assert count==896 and step==8 and bits==128 and order_y==40 and order_v==20
    p=-809035527403023281106366189113116557190
    o=39144488583636033607224698318675318085
    y=[0,p,0,0,o]
    assert -237754174*q < 10**8*p < -237754172*q
    assert 11503531*q < 10**8*o < 11503532*q
    B=terminal(o)
    mats=[]
    for j in range(count):
        assert 2*abs(y[0])>=q or 5*abs(y[1])>=6*q
        y,A=poly(y,verify=True)
        assert (20*y[0] < -q if j<20 else 20*y[0] > q)
        mats.append(A)
    assert mag(offset(y))*10**13<q
    assert mag(mv(B,offset(y),bits))*10**22 < q
    print("Local polynomial checks passed",flush=True)
    bound_green(mats,B)
    print("All checks passed")

if __name__=="__main__":
    verify()
