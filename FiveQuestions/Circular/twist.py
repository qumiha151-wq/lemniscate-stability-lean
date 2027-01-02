"""Zero-weight angular speed and resonant frequency at the positive circle.
Labels of monomials are sorted lists with repetitions, starting at zero.
The validated section coefficients in data come from scatter.py.
"""
from excursions import A,C,r,v,conj
from residues import data
from flint import acb_mat as M
from itertools import combinations_with_replacement as tuples
def reverse(z):return [z[0],-z[1],z[2],-z[3]]
B=[v,list(map(conj,v)),reverse(v),reverse(list(map(conj,v)))]
W=M(B).inv()
def quadratic(p,q):
    return [0,-3*p[0]*q[0]/2,p[0]*q[3],-p[0]*q[2]]
def solve(l,b,c,d):
    x=l*l+A(3)/2
    y=l*l+1
    w=(d+y*b+l*c)/(x*y+A(1)/2)
    a=x*w-b
    return [w,l*w,a,l*a-c]
H={}
for i,j in tuples(range(4),2):
    z=quadratic(B[i],B[j])
    if i!=j:z=[u+t for u,t in zip(z,quadratic(B[j],B[i]))]
    H[i,j]=solve(B[i][1]+B[j][1],*z[1:])
def cubic(q):
    f=[C(0),-A(3)/2 if q[0]==q[1] else A(-3),C(0),C(0)]
    for i in set(q):
        ij=list(q)
        ij.remove(i)
        u,w=B[i],H[tuple(ij)]
        f=[a+b+c for a,b,c in zip(f,quadratic(u,w),quadratic(w,u))]
    return sum(W[i,0]*f[i] for i in range(4))
D1=cubic([0,0,2])/r
D2=cubic([0,1,3])/r
J=C(0,1)
def pair(x,y):return [x+y,J*(x-y)]
def det(p,q):return p[0]*q[1]-p[1]*q[0]
K=[z.real for z in pair(H[0,2][0],H[1,3][0])]
d=[z.real for z in pair(D1,D2)]
L=[z.imag for z in pair(D1,D2)]
R=[x-y for x,y in zip(K,d)]
def ell(i):
    z,c=data[i][:2]
    return [2*(c/z).real,-2*(c/z).imag]
# K = zero-weight part of the angular speed. L = change of argument
# of the unstable frequency. R = dK - d log |Omega| at the circle.
def inside(x,a,b):assert A(a)<x<A(b)
for x,u in zip(K+d+L,[-A(7)/2,A(7).sqrt()/2,-A(39)/20,
                       23*A(7).sqrt()/60,-17*A(7).sqrt()/60,A(7)/20]):
    assert abs(x-u)<A("1e-120")
inside(det(L,R),'.3111','.3112')
inside(det(L,ell('A')),'-.2914','-.2913')
inside(det(L,ell('B')),'.1123','.1124')
for name,t in [('angle',R),('A',ell('A')),('B',ell('B'))]:
    print('twist',name,det(L,t).str(16))
