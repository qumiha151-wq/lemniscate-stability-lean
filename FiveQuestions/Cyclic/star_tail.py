"""Additional dimensionless derivative bounds for the three frozen joins."""
from jets import F, targets, make, der, shift, bern

if not __debug__:
    raise RuntimeError("Do not use python -O")
for i, H in enumerate(targets):
    L=F(1) if not i else F(1,2)
    l=L
    for j,g in enumerate(make(H,L)):
        odd=j%2==0
        r=H-der(g,odd)
        assert r.trig().norm()*(1 if odd else F(10,7))<F(14,10**8)
        if j==0:
            assert r.trig().trig().norm()<F(1,10**8)
        H=-shift(g,odd,l)
        l+=F(3,2)
    a,b=[9,16,26][i],[36,72,102][i]
    assert bern(H)<a and bern(H.trig())<b
    e=F(2,10**7)
    p=F(1,12) if i==0 else F(100,346)
    err=20*e*p
    for j,(r,d) in enumerate([(12*e,21*e),(e,e),(e,e),(a,b)]):
        f=L+F(3*j,2)
        err+=p*(F(31,100)*r+F(17,10)/f*((2*f+F(315,100))*r+F(4,5)*d))
        p*=F(100,12*346)
    assert err<F([10,50,80][i],100000)
    print(i,"tail derivative below", [10,50,80][i],"/ 100000")
