"""Check the polynomial identities using exact multivariate rational arithmetic (python-flint)."""
from flint import fmpq, fmpq_mpoly_ctx

support = fmpq_mpoly_ctx.get(('k','v','P','Q','b'))
k, v, P, Q, b = support.gens()
field = [v, -k**3/2-P-b*Q, -k*Q, 1+k*P]


def along(f):
    return sum(f.derivative(i)*value for i,value in enumerate(field))


g = P**2+k**2+3*k**3*P/2
assert along(along(Q)) == v*P-k**2*Q
assert along(along(along(Q))) + (b*P+3*k*v)*Q + g == 0
assert along(k*v+Q-b*P) == 1+v**2-k**4/2

fast = fmpq_mpoly_ctx.get(('p','invP','e','invE','sigma','x','y','z'))
p, invP, e, invE, sigma, x, y, z = fast.gens()


def reduce(f, circle=False):
    """Reduce the two inverse-variable relations; at a circle also impose p^4=1/2."""
    result = {}
    for key, coefficient in f.to_dict().items():
        key = list(key)
        power_p = key[0]-key[1]
        power_e = key[2]-key[3]
        if circle:
            quotient, power_p = divmod(power_p, 4)
            coefficient *= fmpq(1,2)**quotient
        key[:4] = [max(power_p,0), max(-power_p,0), max(power_e,0), max(-power_e,0)]
        key = tuple(key)
        result[key] = result.get(key, 0) + coefficient
    return fast.from_dict(result)


ks = (e**2*y-1)*invP
vs = (e*z+ks**2*e**3*x)*invP


def rescale(f):
    return reduce(f.compose(ks, vs, p, e**3*x, sigma*invE**3))


originals = [P, Q, along(Q), along(along(Q))]
scales = [1, invE**3, invE**2, invE]
rhs = [-e**4*ks*x, y, z, -sigma*p*x-3*e**3*ks*vs*x-rescale(g)]
for a, scale, f in zip(originals, scales, rhs):
    assert reduce(e*scale*rescale(along(a))-f) == 0

g0 = p**2-invP**2/2
zero = p-p
assert reduce(rescale(g).compose(p,invP,zero,zero,sigma,x,y,z)-g0) == 0
matrix = [[0,0,0,0], [0,0,1,0], [0,0,0,1], [-4*p,-sigma*p,0,0]]
for i, f in enumerate(rhs):
    assert reduce(f.compose(p,invP,zero,zero,sigma,zero,zero,zero),circle=True) == 0
    for j, variable in enumerate([0,5,6,7]):
        df = f.derivative(variable)
        if j == 0:
            df -= invP**2*f.derivative(1)
        df = df.compose(p,invP,zero,zero,sigma,zero,zero,zero)
        assert reduce(df-matrix[i][j],circle=True) == 0
print('Support jets, four rescaled equations, the limiting graph and the circle linearization agree.')
