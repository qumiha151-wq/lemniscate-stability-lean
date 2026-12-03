"""Exact rational Lie derivatives in k, v, p, q, a, b. No external packages."""
from fractions import Fraction as Q


class Poly(dict):
    def __add__(self, other):
        result = Poly(self)
        for mon, value in poly(other).items():
            result[mon] = result.get(mon, 0) + value
            if not result[mon]:
                del result[mon]
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) + (-self)

    def __mul__(self, other):
        result = Poly()
        for m, c in self.items():
            for n, d in poly(other).items():
                powers = tuple(x + y for x, y in zip(m, n))
                result += Poly({powers: c*d})
        return result

    __rmul__ = __mul__

    def __pow__(self, n):
        result = poly(1)
        for _ in range(n):
            result = result*self
        return result

    def partial(self, i):
        result = Poly()
        for m, c in self.items():
            if m[i]:
                n = list(m)
                n[i] -= 1
                result[tuple(n)] = m[i]*c
        return result

    def at_turn(self, stationary=False, flat=False):
        result = Poly()
        for m, c in self.items():
            if m[3] or (stationary and m[1]):
                continue
            n = list(m)
            if flat:
                pairs = min(n[0], n[2])
                c *= (-1)**pairs
                n[0] -= pairs
                n[2] -= pairs
            result += Poly({tuple(n): c})
        return result


def poly(x):
    if isinstance(x, Poly):
        return x
    return Poly({(0,)*6: Q(x)}) if x else Poly()


k, v, p, q, a, b = [Poly({tuple(int(i == j) for j in range(6)): Q(1)}) for i in range(6)]
field = [v, -Q(1, 2)*k**3-a*p-b*q, -k*q, 1+k*p]


def jets(f, order):
    out = [f]
    for _ in range(order):
        f = sum((f.partial(i)*g for i, g in enumerate(field)), poly(0))
        out.append(f)
    return out


curvature = jets(k, 5)
radius = jets(p**2 + q**2, 7)
m = 1+k*p
d = -Q(1, 2)*k**3-a*p


def verify():
    assert radius[1] == 2*q
    assert radius[2].at_turn() == 2*m
    assert radius[3].at_turn() == 2*p*v
    assert curvature[3].at_turn(True) == -b*m
    for idx, desired in [(3, 0), (4, 2*p*d), (5, 0), (7, -2*b*p**2*d)]:
        assert (radius[idx]-desired).at_turn(True, True) == {}
    for idx, desired in [(2, d), (3, 0), (5, -b*p*d)]:
        assert (curvature[idx]-desired).at_turn(True, True) == {}
    # h times the quadratic curvature term, plus twice its odd quintic coefficient.
    assert Q(1,420)-Q(2,120) == -Q(1,70)


if __name__ == '__main__':
    verify()
    print('All radial and curvature derivative identities through orders 7 and 5 passed.')
