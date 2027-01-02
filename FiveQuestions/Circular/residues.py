"""Interval checks of local data shared by the open chains and the closed counts.
scatter.py proves enclosure in these boxes using the normal jet of the section.
"""
from excursions import A,C,r
def box(x):
    return A(x)+A(0,A("1e-15"))
def cm(x,y):
    return C(box(x),box(y))
data={
    'A':(cm('-.611069294746230299','-.791498201890431240'),
         cm('.075564212931701059','1.141343281627625879'),
         cm('.237967378206115244','.354375867845516336'),
         box('.976585158060474189'),box('.669873786352123957')),
    'B':(cm('.259273348341745534','-.847833173348734783'),
         cm('-.537483239148934965','.686176216472921749'),
         cm('.078296598972606062','.203251774221043293'),
         box('.428267373260398798'),box('.177362485512244347'))}
a,b=r.real,r.imag
h=A.pi()/b
decay=(-a*h).exp()
p=data['A'][1]*data['B'][0]
q=data['B'][1]*data['A'][0]
def zero(P):
    return (P.arg()-A.pi()/2)/b
def R(P,x):
    return 2*(P*(-r*x).exp()).real
def phase(x):
    raw=abs(x).log()/(a*h)
    n=raw.floor()
    assert n.is_exact()
    y=raw-n
    assert y>0 and y<1
    return y
def different(x,y):
    assert min(abs(x-y),1-abs(x-y))>A('0.0004')
def roots(P,Q,k):
    U=1+2*Q/P
    m=-U.imag/U.real
    assert U.real>0 and A('.14')<abs(m)<A('.16')
    # Index 0 has positive m, index 1 negative m.
    assert m*(-1)**k>0
    # Isolate every positive zero of sin(b*t)-m*sinh(a*t).
    def f(x):return (b*x).sin()-m*(a*x).sinh()
    def df(x):return b*(b*x).cos()-m*a*(a*x).cosh()
    assert abs(m)*(a*10).sinh()>1
    out=[]
    for i in range(1000):
        x=A(i)/100
        y=A(i+1)/100
        I=x.union(y)
        if not f(I).contains(0):continue
        assert not df(I).contains(0)
        if i==0:continue
        assert not f(x).contains(0) and not f(y).contains(0)
        if f(x)*f(y)>0:continue
        assert f(x)*f(y)<0
        for _ in range(25):
            z=(x+y)/2
            if f(x)*f(z)<0:y=z
            elif f(z)*f(y)<0:x=z
            else:raise ArithmeticError("ambiguous bisection")
        D=x.union(y)
        t=zero(P*(1+(-r*D).exp()))
        B=R(P,t)
        assert (R(P,t+D)+B).contains(0)
        assert (R(Q,t)-R(Q,t+D)+B).contains(0)
        for u in (t,t+D):assert R(-r*P,u)*R(-r*Q,u)>A('.09')
        out.append((D,phase(B)))
    assert len(out)==3-k
    return out
def check():
    assert A('0.458')<decay<A('0.459')
    phi=(p/q).arg()
    assert A('.22')<phi<A('.23')
    assert A(4)<b/a<A('4.1')
    levels=[]
    for l,k,num in [(1,1,453734),(2,1,978231),(1,2,889185)]:
        t=zero(k*p+l*q)
        assert R(-r*p,t)*R(-r*q,t)>1
        s=phase(R(p,t)/l)
        assert abs(s-num/A(10**6))<A('1e-6')
        levels.append(s)
    mixed=[('A',p,q),('B',q,p)]
    for k,(ch,P,Q) in enumerate(mixed):
        values=roots(P,Q,k)
        print(ch+' alternating:',[(x.str(9),s.str(8)) for x,s in values])
        levels.extend(s for x,s in values)
    for i,s in enumerate(levels):
        for t in levels[:i]:different(s,t)
    pure=[]
    for i,(ch,P,Q) in enumerate(mixed):
        z,c,gamma,w,d=data[ch]
        A0=z*c
        ext=phase(R(A0,zero(-r*A0)))
        inner=phase(R(P,zero(Q)))
        # Mixed chain of length three and symmetric chain of length four.
        different(ext,levels[i+1])
        different(ext,inner)
        signed=(z*z*(-r*zero(A0)).exp()/gamma).real
        C0=w*d*signed**3/3
        assert signed<-4 and w>0 and d>0
        rows=[]
        for j in range(1,10):
            corr=1-(-decay)**j if j<9 else 1+A(0,decay**9)
            q0=phase(C0*corr)
            rows.append(q0)
            for s in levels:different(q0,s)
            # One mixed outer edge next to a pure triple.
            different(phase(3*C0*corr),inner)
        pure.append(rows)
        print(ch+' extremum, seam and pure limits:',[s.str(9) for s in (ext,inner,phase(C0))])
    for s in pure[0]:
        for t in pure[1]:different(s,t)
    print('All indicated circle distances exceed 0.0004.')
if __name__=='__main__':check()
