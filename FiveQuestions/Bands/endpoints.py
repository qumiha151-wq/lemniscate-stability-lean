"""Rational enclosures for the three critical turns and second-band floor.

Usage: python -B endpoints.py ./branch
See Count.zh.md for the defect bounds and the use of the branch certificates.
The decimal strings are guesses only. They need not be trusted.
"""
from branches import Q, O, check, val, norm, radius, combine
from pathlib import Path
from subprocess import check_output
import sys

SEEDS = [
    (1851, "0.451838608391250887275758669488098896474848886120729090102792624351668685900885817056",
           "0.227519878325882582020464411094866234228232123040170962926857864998279072298594529587",
           "7.83065879931267556785240286322931058565034033190606003461373878556260346084324921158"),
    (1851, "0.451838608391250887275758769488098896474848886120729090102792624351668685900885817056",
           "0.227519878325882582020464415872282855007459574019609217907605285415711831001786198125",
           "7.83065879931267556785240313500716906559664581933487665823704745986910265390611940206"),
    (1851, "0.451838608391250887275758869488098896474848886120729090102792624351668685900885817056",
           "0.227519878325882582020464420649699475786687024999050161580467970741287776255066308129",
           "7.83065879931267556785240340678502754554295130676365190623947233960681115883173403219"),
    (2038, "0.497560051752199402399276006432225673279138144133253036386577653787892543386573579093",
           "0.171022592471317553735922143899149018915026338198284392420918863750211012955328407556",
           "10.7548070249413189385618477874723239023929625916514710840972541053032912226761923154"),
    (2038, "0.497560051752199402399276006432225673279138144133273036386577653787892543386573579093",
           "0.171022592471317553735922143899149018915026338198285950637899299170569586839494669315",
           "10.7548070249413189385618477874723239023929625916514148065191431252039822206510357439"),
    (3035, "0.740902401222706040231908977878228344189024523349825339529862935203314859065184773218",
           "0.20172603601241805572400254308410064294360745466778157119171483133847711412174292985",
           "10.4092220188199338974306505748185850666165215346183655272741208687124880874784187976"),
    (3035, "0.740902401222706040231908977878228344189024523349845339529862935203314859065184773218",
           "0.201726036012418055724002543084100642943607454667784983678338926328673963313234931111",
           "10.4092220188199338974306505748185850666165215346183711355837985523996647041610850949"),
    (2574, "0.628538749220141922575481885185488847582716372999313436274638638285105728244068748749",
           "0.1847907116219344332202883145839747198151260762030570466852533870189669660468011543580",
           "10.47564491403499243586815643669899812511381196128155239019499351594715265397398178117"),
    (2574, "0.628538749220141922575481886185488847582716372999313436274638638285105728244068748749",
           "0.184790711621934433220288314714852575161439378602922650671027135880790493968881648799",
           "10.4756449140349924358681564353145354124430609478853354115752878915330488269621282783"),
    (2574, "0.628538749220141922575481887185488847582716372999313436274638638285105728244068748749",
           "0.1847907116219344332202883148457304305077526810027882550250388342497561591634319553582",
           "10.47564491403499243586815643393007269977230993448911844568732464711565807466507311191"),
]


def evaluate(h, a, q, bits=412, n=132, steps=128, verify=True):
    """All inputs are integer multiples of 2**-bits. All outputs same units."""
    unit = 1 << bits
    state = unit, 0, h, 0, 0, 0
    if verify:
        check(0 < q <= 12*unit and 0 < a < unit//2 and
              bits >= 410 and n == 132 and steps == 128, "step")
    for m in range(steps):
        u, v, f, g = ([i] for i in state[:4])
        w, cost = state[4:]
        uu = []
        for i in range(n):
            # Exact coefficients of products before scaling.
            t = list(reversed(u))
            b = sum(x*y for x, y in zip(t, u))
            uu.append(b)
            c = sum(x*y for x, y in zip(t, uu))
            d = sum(x*y for x, y in zip(t, g))
            e = sum(x*y for x, y in zip(t, f))
            den = steps * (i+1) * unit
            w += q*u[i] // den
            cost += q*b // (den*unit)
            u.append(q*v[i] // den)
            v.append(q*(2*unit*a*f[i]-c) // (2*den*unit*unit))
            f.append(q*d // (den*unit))
            g.append(q*((a*unit if i == 0 else 0)-e) // (den*unit))
        if verify:
            for series in (u, v, f, g):
                check(sum(map(abs, series)) < 2*unit, "Lipschitz domain")
                check(sum(abs(x) << (3*k) for k,x in enumerate(series)) < 64*unit,
                      "weighted coefficients")
        state = sum(u), sum(v), sum(f), sum(g), w, cost
    return state


def model(exe, i):
    k = 1 if i == 1851 else 2
    head, *lines = check_output([exe, str(k), str(i), str(i)], text=True).splitlines()
    index, anchor, end = map(int, head.split())
    check(index == i, "cell")
    A, B, C, D, E, H = [val(map(int, line.split())) for line in lines]
    check(all(len(z) == 21 and z[20] >= 0 for z in [A,B,C,D,E,H]), "coefficients")
    det = A[2]*B[3] - A[3]*B[2]
    P = combine(A, B[3]/det, B, -A[3]/det)
    R = combine(A, -B[2]/det, B, A[2]/det)
    check([P[2],P[3],R[2],R[3]] == [1,0,0,1], "linear system")
    check(max(abs(p[0])+abs(p[1])/2+radius(p) for p in (P,R)) < Q(1,2),
          "return exists in half-box")
    eta = max(radius(P), radius(R))
    gain = max(abs(B[3])+abs(A[3]), abs(B[2])+abs(A[2])) / abs(det) / (1-eta)
    return Q(anchor,O), Q(end,O), gain, norm(D[1:]), 16*norm(E[1:])


def corrected(i, hh, aa, qq, box):
    unit = 2**412
    h, a, q = (round(unit*Q(x)) for x in (hh,aa,qq))
    anchor, end, gain, dw, de = box
    check(max(abs(4096*Q(h,unit)-i), abs(8192*(Q(a,unit)-anchor)),
              abs(512*(Q(q,unit)-end))) < Q(1,2), "membership")
    _, v, _, j, w, c = evaluate(h,a,q)
    eps = Q(1,2**228)
    distance = gain*(Q(max(abs(v),abs(j)),unit) + eps)
    rw, re = eps + dw*distance, 4*Q(q,unit)*eps + de*distance
    check(max(rw,re) < Q(1,10**60), "posterior error")
    angle, energy = Q(w,unit), 4*Q(q*c,unit**2)
    return h, (angle-rw,angle+rw), (energy-re,energy+re)


def atan(r):
    def partial(n):
        return sum(Q((-1)**j,(2*j+1)*r**(2*j+1)) for j in range(n))
    return partial(54), partial(55)


def ratio(x):
    a,b = atan(5)
    c,d = atan(239)
    check(x[0] <= x[1] < 0, "signed angle")
    return -x[1]/(16*b-4*c), -x[0]/(16*a-4*d)


def bottom(group,k):
    l,m,r = [x[k] for x in group]
    a,b,c = [x[0] for x in group]
    check(a < b < c and m[1] < min(l[0],r[0]), "interior minimum")
    # Compare both secant slopes with the opposite half-interval.
    return m[0]-max((r[1]-m[0])*Q(b-a,c-b), (l[1]-m[0])*Q(c-b,b-a)), m[1]


def certify(exe):
    def values(i):
        box = model(exe,i)
        return [corrected(*row,box) for row in SEEDS if row[0] == i]
    top = ratio(bottom(values(1851),1))
    lower, upper = values(3035), values(2038)
    for a,b in (lower,upper):
        check(a[0] < b[0] and a[1][1] < b[1][0], "order")
    check(lower[0][2][1] < 160 < lower[1][2][0] and
          upper[1][2][1] < 160 < upper[0][2][0], "cost crossings")
    left, right = [ratio((a[1][0],b[1][1])) for a,b in (lower,upper)]
    mid = values(2574)
    half = ratio((mid[0][1][0],mid[2][1][1]))
    return top, left, right, bottom(mid,2), half


def enclose(x, digits=48):
    a,b = x
    scale = 10**digits
    lo = a*scale // 1
    check(lo < a*scale <= b*scale < lo+1, "one last-place unit")
    return lo, lo+1


if __name__ == "__main__":
    results = certify(str(Path(sys.argv[1]).resolve()))
    for name,x in zip(["PEAK", "LEFT", "RIGHT", "MIN_COST", "MIN_TURN"], results):
        digits = 25 if name == "MIN_TURN" else 48
        bounds = enclose(x,digits)
        if name in ("PEAK","LEFT","RIGHT"):
            import count
            check(count.DEN == 10**digits and bounds == getattr(count,name), name)
        print(name, *bounds, "divided by 10^"+str(digits))
