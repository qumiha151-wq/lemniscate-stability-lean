"""Count primitive noncircular shapes in the proved sector U/q^2 <= 160.

Only Python integer arithmetic is used. Inputs are denominator caps or a
single turn p/q, never an upper bound on U. The enclosing fractions below
are the strict bounds certified by endpoints.py and recorded in endpoints.txt.
"""
from argparse import ArgumentParser
from math import gcd

DEN = 10**48
PEAK = (234315139166000134407160210835313169332914498459, 234315139166000134407160210835313169332914498460)
LEFT = (602348615758128207885969126802201848464857894127, 602348615758128207885969126802201848464857894128)
RIGHT = (661454138741635854991097039317179141102558499018, 661454138741635854991097039317179141102558499019)


def gap(bounds, den=DEN):
    """Adjacent exterior fractions and the first fraction strictly inside."""
    lo, hi = bounds
    if not 0 < lo < hi < den:
        raise ValueError("interval must be inside (0,1)")
    a,b,c,d = 0,1,1,1
    while True:
        if (a+c)*den <= lo*(b+d):
            step = (lo*b-a*den) // (c*den-lo*d)
            a,b = a+step*c,b+step*d
        elif (a+c)*den >= hi*(b+d):
            step = (c*den-hi*d) // (hi*b-a*den)
            c,d = c+step*a,d+step*b
        else:
            if not (a*den <= lo*b and hi*d <= c*den and b*c-a*d == 1):
                raise ArithmeticError("Farey neighbors")
            return (a,b),(c,d),(a+c,b+d)


def exact_cap():
    return min(gap(b)[-1][1] for b in (PEAK,LEFT,RIGHT))-1


def intervals(q, outer=False):
    """Inclusive integer ranges for positive p, before removing common factors."""
    if q < 1:
        raise ValueError("denominator must be positive")
    if outer:
        return (1, (q * PEAK[1] - 1) // DEN), (
            1 + q * LEFT[0] // DEN, (q * RIGHT[1] - 1) // DEN)
    return (1, q * PEAK[0] // DEN), (
        (q * LEFT[1] + DEN - 1) // DEN, q * RIGHT[0] // DEN)


def lookup(p, q):
    if q <= 0:
        raise ValueError("denominator must be positive")
    d = gcd(p, q)
    p, q = abs(p) // d, q // d
    if p == 0:
        return p, q, ("Bernoulli",)
    for k, (lo, hi) in enumerate(intervals(q)):
        if lo <= p <= hi:
            if k:
                return p, q, ("second band",)
            low = "low, embedded" if p == 1 and q >= 6 else "low"
            return p, q, (low, "high")
    for k, (lo, hi) in enumerate(intervals(q, True)):
        if lo <= p <= hi:
            return p, q, ("unresolved 0/1" if k else "unresolved 0/1/2",)
    return p, q, ()


def records(q):
    """Emit one record per turn, keeping unresolved cases visible."""
    if q == 1:
        yield lookup(0, 1)
    for lo, hi in intervals(q, True):
        for p in range(lo, hi + 1):
            if gcd(p, q) == 1:
                yield lookup(p, q)


def primitive_counts(n):
    """Rows 1..n. Columns are inner/outer pairs by band, with multiplicities."""
    if n <= 0:
        raise ValueError("the cap must be positive")
    rows = [[0, 0, 0, 0]]
    for q in range(1, n + 1):
        bounds = [intervals(q, outer) for outer in (False, True)]
        rows.append([mult * max(hi - lo + 1, 0)
                     for k, mult in enumerate((2, 1))
                     for pair in bounds for lo, hi in [pair[k]]])
    # Every fraction in a range is the expansion of exactly one reduced
    # fraction with denominator d | q. The four endpoint tests are homogeneous.
    for d in range(1, n + 1):
        row = rows[d]
        for q in range(2*d, n+1, d):
            for k in range(4):
                rows[q][k] -= row[k]
    return rows


def totals(n):
    rows = primitive_counts(n)
    a, b, c, d = map(sum, zip(*rows))
    if not (0 <= a <= b and 0 <= c <= d):
        raise ArithmeticError("inconsistent inclusion bounds")
    return {"q at most": n, "Bernoulli": 1, "first band, positive turn": (a, b),
            "second band": (c, d), "noncircular shapes": (1+a+c, 1+b+d),
            "embedded": max(0, n-5)}


def floor_total(n, a, b, den=DEN):
    """Sum floor((a*i+b)/den) over 0 <= i < n via Euclidean division."""
    total = 0
    while True:
        qa,a = divmod(a,den)
        qb,b = divmod(b,den)
        total += qa*(n*(n-1)//2) + qb*n
        n,b = divmod(a*n+b,den)
        if not n:
            return total
        a,den = den,a


def mertens(bound):
    """Build the summatory Moebius function with a finite prefix and memoization."""
    from array import array
    from functools import lru_cache
    from itertools import accumulate
    primes = array('I')
    mu = array('b',[0,1]) + array('b',[2])*(bound-1)
    for k in range(2,bound+1):
        if mu[k] == 2:
            primes.append(k)
            mu[k] = -1
        for p in primes:
            v = k*p
            if v > bound:
                break
            if not k % p:
                mu[v] = 0
                break
            mu[v] = -mu[k]
    prefix = array('i',accumulate(mu))

    @lru_cache(None)
    def large(n):
        m = 1
        i = 2
        while i <= n:
            s = n//i
            j = n//s
            m -= (j-i+1)*(prefix[s] if s <= bound else large(s))
            i = j+1
        return m

    return lambda n: prefix[n] if n <= bound else large(n)


def fast(n, bound=None):
    """Exact totals up to the certificate. Very large inputs can be expensive."""
    if not 0 < n <= exact_cap():
        raise ValueError("outside the certificate for exact totals")
    if bound is None:
        # This tuning parameter affects running time only.
        bound = min(n, 6000000, max(2000, 2**(2*n.bit_length()//3)))
    M = mertens(bound)
    first, second = 0,0
    i, prev = 1,0
    while i <= n:
        t = n//i
        j = n//t
        ms = M(j)
        delta = ms-prev
        if delta:
            first += delta*floor_total(t,PEAK[0],PEAK[0])
            second += delta*(floor_total(t,RIGHT[0],RIGHT[0]) -
                             floor_total(t,LEFT[1],LEFT[1]-1))
        i,prev = j+1,ms
    return {"q at most": n, "Bernoulli": 1,
            "first band, positive turn": 2*first, "second band": second,
            "noncircular shapes": 1+2*first+second, "embedded": max(0, n-5)}


def separation():
    for name,pair in zip(["PEAK","LEFT","RIGHT"],(PEAK,LEFT,RIGHT)):
        a,b,m = gap(pair)
        print(name, *[f"{p}/{q}" for p,q in (a,b,m)])
    print("All turns through denominator",exact_cap(),"separated.")


def verify():
    """Independent gcd count and tests at the boundaries of the certificates."""
    rows = primitive_counts(15923)
    for q in range(1, 15924):
        a, b, c, d = rows[q]
        if not (0 <= a == b and 0 <= c == d):
            raise ArithmeticError(q)
        if q <= 500:
            # Compare against raw inequalities, without constructing the intervals.
            first, second = 0, 0
            for p in range(1, q):
                if gcd(p, q) != 1:
                    continue
                if DEN*p <= q*PEAK[0]:
                    first += 2
                if q*LEFT[1] <= DEN*p <= q*RIGHT[0]:
                    second += 1
            if (a, c) != (first, second):
                raise ArithmeticError((q, a, c))
    tests = [
        (0, 7, ("Bernoulli",)), (1, 5, ("low", "high")),
        (-3, 18, ("low, embedded", "high")), (3, 5, ()),
        (3731, 15923, ()), (5, 8, ("second band",)), (2, 3, ()),
        (PEAK[0], DEN, ("low", "high")), (PEAK[1], DEN, ()),
        (LEFT[0], DEN, ()), (LEFT[1], DEN, ("second band",)),
        (RIGHT[0], DEN, ("second band",)), (RIGHT[1], DEN, ()),
    ]
    for p, q, expected in tests:
        if lookup(p, q)[2] != expected:
            raise ArithmeticError((p, q, expected))
    for pair in (PEAK,LEFT,RIGHT):
        a,b,m = gap(pair)
        if not lookup(*m)[2][0].startswith("unresolved"):
            raise ArithmeticError(m)
    for n in (1, 6, 147, 500, 15922, 15923, 100000):
        expected = totals(n)
        for key,value in fast(n,bound=17).items():
            if expected[key] not in (value,(value,value)):
                raise ArithmeticError((n,key,value,expected[key]))
    if fast(15922)["noncircular shapes"] != 40667971:
        raise ArithmeticError("original prefix")
    if exact_cap() != 708888708784840030693414:
        raise ArithmeticError("separation")


def main():
    ap = ArgumentParser(description=__doc__)
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--cap", type=int, help="count all primitive fractions through this denominator")
    g.add_argument("--row", type=int, help="list every admissible turn at this denominator")
    g.add_argument("--turn", nargs=2, type=int, metavar=("P", "Q"), help="look up one fraction")
    g.add_argument("--check", action="store_true", help="run exact integer consistency checks")
    g.add_argument("--gaps", action="store_true", help="print the exterior Farey fractions")
    args = ap.parse_args()
    if args.check:
        verify()
        print("Verified integer counts and endpoint tests.")
    elif args.gaps:
        separation()
    elif args.row is not None or args.turn is not None:
        source = records(args.row) if args.row is not None else [lookup(*args.turn)]
        for p, q, names in source:
            print(f"{p}/{q}", " | ".join(names) or "no noncircular shape in this sector")
    else:
        n = 10**9 if args.cap is None else args.cap
        for key, value in fast(n).items():
            print(key, value)


if __name__ == "__main__":
    main()
