"""Optional exact rational check of the three-term elliptic estimates in EulerConstants.md."""
from fractions import Fraction as R

def M(t):
    return 4*t/(1+t)**2

def K(z):
    return 1+z/4+9*z**2/64+25*z**3/256

def E(z):
    return 1-z/4-3*z**2/64-5*z**3/256

def A(t,v):
    return 4*(1-v*v)+(3+2*t-t*t)*(1+v)**2

eps=R(3,10**11)
rows=[(R(".411437101"), R(".046332571048")), (R(".411437103"), R(".046332571542"))]
for i,(t,l) in enumerate(rows):
    r=l+R(1,10**12)
    assert M(l)<t*t<M(r)
    assert R(".826114765")<M(t)<R(".826114767")
    assert r**2<R(".00215")
    lo,hi=l*l,r*r
    assert hi**4/(1-hi)<eps
    if i==0:
        assert 8*(E(hi)-eps)-A(t,r)*(K(hi)+eps)>R(2,10**9)
    else:
        assert 8*E(lo)-A(t,l)*K(lo)<-R(2,10**9)
    assert R("28.109901")<8*(6*t-1-t*t)*((1+l)*K(lo)*R("3.1415926")/2)**2
    assert 8*(6*t-1-t*t)*((1+r)*(K(hi)+eps)*R("3.1415927")/2)**2<R("28.109904")
print("Both signs and both energy bounds verified by fractions.")
