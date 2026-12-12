"""Certified transverse sign for the positive unstable orbit. python-flint 0.9.0."""
from flint import arb, arb_poly, ctx


def unstable():
    # Power series in z, z' = z, evaluated at z = 1/32.
    n = 60
    k, v, f, g = polys = [arb_poly([0,1]), arb_poly([0,1]),
                           arb_poly([0,1]), arb_poly([1])]
    for j in range(2,n+1):
        r, c = (k*g)[j], (k*k*k)[j]
        k[j] = (r-j*c/2)/(j**3-1)
        v[j] = j*k[j]
        f[j] = (k[j]+r)/j
        g[j] = -(k*f)[j]/j
    # The omitted tail of each component is at most (1/8)^n/28.
    return [p(arb(1)/32)+arb(0,arb(2)**(-3*n)) for p in polys]


def field(z):
    k,v,f,g = z
    return v, f-k*k*k/2, k*g, -k*f


def tube(z,h):
    width = [2*h*abs(j).upper()+arb(1)/64 for j in field(z)]
    for _ in range(25):
        box = [j+arb(0,r.upper()) for j,r in zip(z,width)]
        req = [h*abs(j).upper() for j in field(box)]
        if all(x<y for x,y in zip(req,width)):
            return box
        width = [r if x<r else 2*x+arb(1)/64 for x,r in zip(req,width)]
    raise ArithmeticError("Tube verification failed")


def jets(z,n):
    k,v,f,g = polys = [arb_poly([j]) for j in z]
    for i in range(n):
        row = v[i],f[i]-(k*k*k)[i]/2,(k*g)[i],-(k*f)[i]
        for poly,c in zip(polys,row):
            poly[i+1] = c/(i+1)
    return polys


def main():
    ctx.prec = 160
    z = unstable()
    n,order = 384,30
    h = arb(22)/n
    power = h**order
    for _ in range(n):
        box = tube(z,h)
        centre,rem = jets(z,order-1),jets(box,order)
        z = [a(h)+power*b[order] for a,b in zip(centre,rem)]
    k,v,f,g = z
    k2 = k*k/2
    A = (k2*k2+v*v).sqrt()
    radius = v*f-k2*g
    transverse = -k2*f-v*g
    eta,zeta = -radius/A,transverse/A
    U,w = k/A.sqrt(),v/A
    psi = U*U*U*(eta*eta-zeta*zeta/2)/6-U*w*eta*zeta/2
    I = transverse/A.sqrt()
    J = I-psi/A
    print("h =",radius.str(20),"I =",I.str(20),"J =",J.str(20))
    if not (radius>11 and -arb(76)/100<J and J< -arb(73)/100):
        raise ArithmeticError("Sign verification failed")
    print("Verified h > 11 and -0.76 < J < -0.73.")


if __name__ == "__main__":
    main()
